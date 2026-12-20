"""Window probe: what the windowed KMS certificate cannot see, measured locally at a teacher.

For each teacher θ*: the gauge of θ ↦ H (ker ∂H/∂θ), the local rank of ∂(KMS defect matrix)/∂θ for the
primary window and for enlarged ones, and every blind direction beyond the gauge: its dH, decomposed
into sector projectors and tested for centrality against the triple.

  "ccm"   (default): D(Y) ≅ ℝ¹⁰, window π(A_F). Pre-registered in build plan §10b (predicted: gauge 4,
          rank ∂H 6, KMS rank 5, blind dH ∝ P_q, the quark sector).
  "mixed" the old T-only Γm space, tree window. Results recorded in §10a (blind dH = P_LH-lepton).
  "oneforms" the §10c pre-training checks for the fixed one-form window W₁ (D₀ seeds 900–902): local
          rank 5 with the blind dH ∝ P_q, and no trace trap (defect at H = 0 strictly positive).
  "ps"    the §10e checks for the Pati–Salam window W_PS (A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ)): [T, π_PS] ≠ 0,
          P_q not central, local rank 6/6, teacher 101's second root fails, no trace trap.

Lean: FiniteDim/KMSCentralBlind.lean (a central dH is invisible to IsEpsKMSOn on the window).

Run:  cd Atlas && PYTHONPATH=. .venv/bin/python spectral/window_probe.py [ccm|mixed|oneforms|ps]
"""
import sys

import numpy as np
import torch

from spectral import admissible, identify, triple
from spectral.triple import DTYPE

BETA = 1.0
N = 64


def kernel(J: torch.Tensor, rel_tol: float = 1e-8):
    _, s, Vh = torch.linalg.svd(J)
    r = int((s > rel_tol * s[0]).sum())
    return r, Vh[r:].T


def sectors() -> dict:
    """The 8 copy × chirality × (lepton | quark) projectors."""
    out = {}
    for copy in (1, 2):
        for hn, rows in (("L", (0, 1)), ("R", (2, 3))):
            for ln, cols in (("lep", (0,)), ("q", (1, 2, 3))):
                out[f"copy{copy}:{hn}:{ln}"] = (admissible.sector_projector(1, rows, cols) if copy == 1
                                                else admissible.sector_projector(2, cols, rows))
    return out


def yukawa_weights(v: torch.Tensor, space: str) -> dict:
    """|v| restricted to each Yukawa pair (ccm coordinates only)."""
    if space != "ccm":
        return {}
    return {name: round(float(v[2 * k:2 * k + 2].norm()), 3) for k, name in enumerate(("ν", "u", "e", "d", "R"))}


def probe(space: str = "ccm", teachers=(101, 102, 103)) -> None:
    data = admissible.load(space)
    m = triple.AdmissibleDirac(data)
    W, I = m.W, torch.eye(N, dtype=DTYPE)
    Pq = torch.as_tensor(admissible.quark_projector(), dtype=DTYPE)
    Plh = torch.as_tensor(admissible.lh_lepton_projector(), dtype=DTYPE)
    S = sectors()
    Smat = np.stack([x.ravel() for x in S.values()], 1)
    basis_D = list(m.basis)
    g = torch.Generator().manual_seed(7)
    R = torch.randn(N, N, generator=g, dtype=DTYPE)
    R = R + R.T
    print(f"space {space}   parameters {m.dim}   primary window {m.window} (|W| = {len(W)})   β = {BETA}")

    for ts in teachers:
        th, Hs, tau, _ = identify.teacher(m, ts, BETA)
        JH = torch.autograd.functional.jacobian(lambda t: triple.hamiltonian(m(t)).reshape(-1), th)
        rH, KH = kernel(JH)
        print(f"\n=== teacher {ts} ===")
        print(f"rank ∂H/∂θ = {rH}/{m.dim}   gauge = {m.dim - rH}")
        for k in range(KH.shape[1]):
            print(f"  gauge vector {k}: Yukawa weights {yukawa_weights(KH[:, k], space)}")
        img = JH.numpy()
        for name, X in (("P_q", Pq), ("I", I), ("P_LH", Plh)):
            c, *_ = np.linalg.lstsq(img, X.numpy().ravel(), rcond=None)
            print(f"  {name:4s} in image of ∂H/∂θ: residual {np.linalg.norm(img @ c - X.numpy().ravel()):.1e}")

        def rank_with(window: torch.Tensor, extra=lambda D, H: []):
            def f(t):
                D = m(t)
                H = triple.hamiltonian(D)
                ops = torch.cat([window, torch.stack(extra(D, H))]) if extra(D, H) else window
                return triple.kms_defect_matrix(tau, H, BETA, ops).reshape(-1)
            return kernel(torch.autograd.functional.jacobian(f, th))

        tests = {"W": (W, lambda D, H: []),
                 "W ∪ {1}": (W, lambda D, H: [I]),
                 "W ∪ {H}": (W, lambda D, H: [H]),
                 "W ∪ {1, H}": (W, lambda D, H: [I, H]),
                 "W ∪ {D}": (W, lambda D, H: [D]),
                 "W ∪ {[D,a] : a ∈ W}": (W, lambda D, H: [D @ a - a @ D for a in W]),
                 "W ∪ {J}": (W, lambda D, H: [m.J]),
                 "W ∪ {random symmetric}": (W, lambda D, H: [R])}
        if space == "ccm":
            for kind in ("bimodule", "tree"):
                tests[f"window {kind}"] = (torch.as_tensor(admissible.window_operators(data, kind), dtype=DTYPE),
                                           lambda D, H: [])
        print(f"local rank of ∂(KMS defect)/∂θ   (ceiling = rank ∂H = {rH})")
        for name, (win, ex) in tests.items():
            r, _ = rank_with(win, ex)
            print(f"  {name:26s} rank {r}/{m.dim}   blind beyond gauge: {rH - r}")

        _, KK = rank_with(W)
        P = KK - KH @ (KH.T @ KK)                       # KMS-kernel directions that change H
        _, s_, Vh_ = torch.linalg.svd(P)
        nb = int((s_ > 1e-6).sum())
        for b in range(nb):
            v = (KK @ Vh_.T)[:, b]
            dH = (JH @ v).reshape(N, N)
            dH = dH / dH.abs().max()
            coef, *_ = np.linalg.lstsq(Smat, dH.numpy().ravel(), rcond=None)
            resid = np.linalg.norm(Smat @ coef - dH.numpy().ravel())
            cos = float((dH * Pq).sum() / (dH.norm() * Pq.norm()))
            fit = np.linalg.lstsq(np.stack([Pq.numpy().ravel(), I.numpy().ravel()], 1), dH.numpy().ravel(), rcond=None)
            r_fit = np.linalg.norm(np.stack([Pq.numpy().ravel(), I.numpy().ravel()], 1) @ fit[0] - dH.numpy().ravel())
            comm = lambda X: float((dH @ X - X @ dH).abs().max())
            print(f"blind direction {b}: Yukawa weights {yukawa_weights(v, space)}")
            print(f"  dH in sector coordinates (resid {resid:.1e}): "
                  + str({k: round(float(c), 4) for k, c in zip(S, coef) if abs(c) > 1e-6}))
            print(f"  cos(dH, P_q) = {cos:+.6f}   dH ∈ span{{P_q, 1}}: resid {r_fit:.1e} (coeffs {np.round(fit[0], 6)})")
            print(f"  max ‖[dH, ·]‖: H* {comm(Hs):.1e}  window {max(comm(a) for a in W):.1e}  "
                  f"all basis D {max(comm(D) for D in basis_D):.1e}  J {comm(m.J):.1e}  Γm {comm(m.Gamma):.1e}")


def oneforms_checks(teachers=(101, 102, 103), d0_seeds=(900, 901, 902)) -> None:
    """§10c checks 1 and 2, at every teacher × D₀ seed."""
    data = admissible.load("ccm")
    m = triple.AdmissibleDirac(data)
    Pq = admissible.quark_projector().ravel()
    Z = torch.zeros(N, N, dtype=DTYPE)
    th_c = torch.tensor([1., 0, 0.7, 0, 1., 0, 0.7, 0, 0, 0], dtype=DTYPE)       # §10b's commutant H
    H_c = triple.hamiltonian(m(th_c))
    pi = torch.as_tensor(data["pi"], dtype=DTYPE)
    for seed in d0_seeds:
        D0 = identify.reference_dirac(m, seed)
        W1 = torch.as_tensor(admissible.one_form_window(data, D0.numpy()), dtype=DTYPE)
        Wg = torch.cat([pi, torch.stack([D0 @ b - b @ D0 for b in pi])])         # π ∪ [D₀, a] (generators)
        print(f"\n=== D₀ seed {seed}: |W₁| = {len(W1)} ===")
        for ts in teachers:
            th, Hs, tau, _ = identify.teacher(m, ts, BETA)
            JH = torch.autograd.functional.jacobian(lambda t: triple.hamiltonian(m(t)).reshape(-1), th)
            rH, KH = kernel(JH)
            out = []
            for name, W in (("W₁", W1), ("π∪[D₀,a]", Wg)):
                J = torch.autograd.functional.jacobian(
                    lambda t: triple.kms_defect_matrix(tau, triple.hamiltonian(m(t)), BETA, W).reshape(-1), th)
                r, KK = kernel(J)
                P = KK - KH @ (KH.T @ KK)
                U, s_, _ = torch.linalg.svd(P, full_matrices=False)
                blind = (JH @ U[:, s_ > 1e-6]).numpy()
                cos = [abs(float(b @ Pq / (np.linalg.norm(b) * np.linalg.norm(Pq)))) for b in blind.T]
                out.append(f"{name}: rank {r}/{rH}, blind {blind.shape[1]}, |cos(dH, P_q)| {np.round(cos, 10)}")
            d0 = float(triple.kms_defect(tau, Z, BETA, W1))
            dc = float(triple.kms_defect(tau, H_c, BETA, W1))
            print(f"teacher {ts}:  " + "   ".join(out) + f"   defect at H=0 {d0:.3e}   at commutant H {dc:.3e}")


def ps_checks(teachers=(101, 102, 103), d0_seeds=(900, 901, 902)) -> None:
    """§10e predictions 1–3 and the trace-trap check, at every teacher × D₀ seed."""
    from spectral.test_spectral import THETA_SECOND_ROOT_101
    data = admissible.load("ccm")
    m = triple.AdmissibleDirac(data)
    PS = admissible.pati_salam_action().astype(float)
    T = admissible.dirac_basis(data)[8:10]
    Pq = admissible.quark_projector()
    print(f"prediction 1 (structural): max ‖[T, π_PS(a)]‖ = {max(np.abs(t @ a - a @ t).max() for t in T for a in PS):.2f}"
          f"   (on π_CCM it was 0)")
    print(f"prediction 3 (structural): max ‖[P_q, π_PS(a)]‖ = {max(np.abs(Pq @ a - a @ Pq).max() for a in PS):.2f}")
    Z = torch.zeros(N, N, dtype=DTYPE)
    Hsp = triple.hamiltonian(m(torch.tensor(THETA_SECOND_ROOT_101, dtype=DTYPE)))
    for seed in d0_seeds:
        D0 = identify.reference_dirac(m, seed)
        W = torch.as_tensor(admissible.one_form_window(data, D0.numpy(), algebra=PS), dtype=DTYPE)
        print(f"\n=== D₀ seed {seed}: |W_PS| = {len(W)} ===")
        for ts in teachers:
            th, Hs, tau, _ = identify.teacher(m, ts, BETA)
            JH = torch.autograd.functional.jacobian(lambda t: triple.hamiltonian(m(t)).reshape(-1), th)
            rH, KH = kernel(JH)
            J = torch.autograd.functional.jacobian(
                lambda t: triple.kms_defect_matrix(tau, triple.hamiltonian(m(t)), BETA, W).reshape(-1), th)
            r, _ = kernel(J)
            extra = (f"   θ_s defect {float(triple.kms_defect(tau, Hsp, BETA, W)):.2e}" if ts == 101 else "")
            print(f"teacher {ts}: local rank {r}/{rH}   defect at H=0 {float(triple.kms_defect(tau, Z, BETA, W)):.2e}"
                  f"   teacher defect {float(triple.kms_defect(tau, Hs, BETA, W)):.1e}" + extra)


if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else "ccm"
    {"oneforms": oneforms_checks, "ps": ps_checks}.get(arg, lambda: probe(arg))()
