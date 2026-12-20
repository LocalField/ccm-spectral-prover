"""Recurrence-sourced ρ: log-domain mirror descent on the free energy (FiniteDim_Model_Construction §10).

    L_{t+1} = (1 − η)·L_t − η·β·H,        ρ_t = e^{L_t} / Tr e^{L_t}

This is mirror descent, with the von Neumann entropy as the mirror map, on F(ρ) = E(ρ) − S(ρ)/β.
Its unique fixed point is gibbs H β, because that is F's unique argmin (KleinEquality.lean
freeEnergy_eq_iff_gibbs). In L it is an affine contraction with K = 1 − η:
L_t + βH = (1 − η)^t (L_0 + βH), an explicit modulus.

What is NOT in Lean: the dynamics, and the monotone decrease of the free-energy gap along it (a
Kubo–Mori variance argument, [∥]). Both are therefore asserted at every step, never assumed.
The certificates that measure it ARE Lean-defined (triple.py).

v2 swaps this for a detailed-balance generator whose rate is H's spectral gap, so that the
convergence modulus depends on the learned D. Here the rate is η, independent of H.

Run the smoke trajectory:  cd Atlas && .venv/bin/python -m spectral.recurrence
"""
from dataclasses import dataclass, field

import torch

from . import triple
from .triple import DTYPE


def normalized_state(L: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """(ρ, log ρ) from an unnormalised log-domain state L. log ρ is exact: L − log Tr e^{L}."""
    c = triple._spectral_edge(L, largest=True)
    shifted = L - c[..., None, None] * triple._eye_like(L)
    expL = torch.linalg.matrix_exp(shifted)
    log_norm = torch.log(triple._tr(expL))
    rho = expL / torch.exp(log_norm)[..., None, None]
    log_rho = shifted - log_norm[..., None, None] * triple._eye_like(L)
    return rho, log_rho


def step(L: torch.Tensor, H: torch.Tensor, beta: float, eta: float) -> torch.Tensor:
    return (1.0 - eta) * L - eta * beta * H


@dataclass
class Trajectory:
    gap: list = field(default_factory=list)            # free-energy gap, ≥ 0 (freeEnergy_le_of_state)
    umegaki: list = field(default_factory=list)        # S(ρ_t ‖ σ_β)
    identity_residual: list = field(default_factory=list)  # |β·gap − umegaki| (umegaki_gibbs_eq_free_energy)
    kms: list = field(default_factory=list)            # smallest ε with IsEpsKMSOn on the window
    trace_error: list = field(default_factory=list)
    min_eig: list = field(default_factory=list)
    commutator: list = field(default_factory=list)     # ‖[ρ_t, H]‖: how non-commutative the path is
    rho: torch.Tensor | None = None                    # final state, carrying gradients
    log_rho: torch.Tensor | None = None


class CertificateViolation(AssertionError):
    pass


def run(H: torch.Tensor, beta: float, eta: float, L0: torch.Tensor, steps: int,
        W: torch.Tensor | None = None, check: bool = True, tol: float = 1e-9) -> Trajectory:
    """Iterate the recurrence, evaluating every certificate at every step (t = 0 … steps)."""
    if not 0.0 < eta <= 1.0:
        raise ValueError(f"η must be in (0, 1], got {eta}")
    _, log_sigma = triple.gibbs(H, beta)
    traj = Trajectory()
    L = L0
    for t in range(steps + 1):
        rho, log_rho = normalized_state(L)
        gap = triple.free_energy_gap(rho, log_rho, H, beta)
        um = triple.umegaki(rho, log_rho, log_sigma)
        with torch.no_grad():
            traj.gap.append(float(gap))
            traj.umegaki.append(float(um))
            traj.identity_residual.append(float((beta * gap - um).abs()))
            traj.kms.append(float(triple.kms_defect(rho, H, beta, W)) if W is not None else float("nan"))
            traj.trace_error.append(float((triple._tr(rho) - 1).abs()))
            traj.min_eig.append(float(torch.linalg.eigvalsh(rho).min()))
            traj.commutator.append(float((rho @ H - H @ rho).norm()))
        if check:
            _check(traj, t, tol)
        if t < steps:
            L = step(L, H, beta, eta)
    traj.rho, traj.log_rho = rho, log_rho
    return traj


def _check(traj: Trajectory, t: int, tol: float) -> None:
    scale = 1.0 + abs(traj.umegaki[t])
    if traj.identity_residual[t] > tol * scale:
        raise CertificateViolation(f"t={t}: β·gap ≠ umegaki (residual {traj.identity_residual[t]:.3e})")
    if traj.gap[t] < -tol * scale:
        raise CertificateViolation(f"t={t}: free-energy gap negative ({traj.gap[t]:.3e})")
    if t > 0 and traj.gap[t] > traj.gap[t - 1] + tol * scale:
        raise CertificateViolation(f"t={t}: gap increased {traj.gap[t-1]:.6e} → {traj.gap[t]:.6e}")
    if traj.trace_error[t] > tol:
        raise CertificateViolation(f"t={t}: Tr ρ ≠ 1 ({traj.trace_error[t]:.3e})")
    if traj.min_eig[t] < -tol:
        raise CertificateViolation(f"t={t}: ρ not PSD (min eig {traj.min_eig[t]:.3e})")


def scaled_theta(model: triple.AdmissibleDirac, theta: torch.Tensor, h_max: float) -> torch.Tensor:
    """Rescale θ so that λ_max(H) = h_max (H is quadratic in θ)."""
    with torch.no_grad():
        lam = triple._spectral_edge(triple.hamiltonian(model(theta)), largest=True)
    return theta * (h_max / lam).sqrt()


def main() -> None:
    torch.manual_seed(0)
    model = triple.AdmissibleDirac()
    beta, eta, steps, h_max = 1.0, 0.25, 40, 4.0

    target = scaled_theta(model, torch.randn(model.dim, dtype=DTYPE), h_max)
    start = scaled_theta(model, torch.randn(model.dim, dtype=DTYPE), h_max)
    D, D0 = model(target), model(start)
    H, H0 = triple.hamiltonian(D), triple.hamiltonian(D0)
    _, L0 = triple.gibbs(H0, beta)              # start at the Gibbs state of a DIFFERENT admissible D

    rep = triple.exactness_report(D, model.Gamma)
    print("admissible D (target)")
    print(f"  self-adjoint {rep['self_adjoint']:.1e}  odd {rep['odd']:.1e}  "
          f"H symmetric {rep['H_symmetric']:.1e}  H min eig {rep['H_min_eig']:.2e}")
    eigs = rep["D_eigs"]
    print(f"  spec(D) symmetric about 0: {abs(eigs + eigs[::-1]).max():.1e}   "
          f"top |λ|: {[round(float(x), 4) for x in sorted(abs(eigs))[-6:][::-1]]}")
    print(f"  §7 twisted pairing: {triple.twisted_pairing_logs(target, model.G)}")
    print(f"  ‖[H, H0]‖ = {float((H @ H0 - H0 @ H).norm()):.3f}  (start and target do not commute)\n")

    traj = run(H, beta, eta, L0, steps, W=model.W)
    print(f"{'t':>3} {'gap':>12} {'umegaki':>12} {'|βgap−S|':>10} {'KMS ε':>11} {'‖[ρ,H]‖':>9}")
    for t in list(range(0, 10)) + list(range(10, steps + 1, 5)):
        print(f"{t:>3} {traj.gap[t]:>12.6e} {traj.umegaki[t]:>12.6e} "
              f"{traj.identity_residual[t]:>10.1e} {traj.kms[t]:>11.4e} {traj.commutator[t]:>9.4f}")
    ratios = [traj.gap[t + 1] / traj.gap[t] for t in range(steps - 5, steps) if traj.gap[t] > 0]
    print(f"\nlate gap ratio ≈ {sum(ratios)/len(ratios):.4f}   (asymptotic (1−η)² = {(1-eta)**2:.4f}; "
          f"only the log-space contraction (1−η) is exact at every step)")
    print("all per-step certificates held.")


if __name__ == "__main__":
    main()
