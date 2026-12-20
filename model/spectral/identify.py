"""M2: teacher–student identifiability. Is an admissible D* recoverable from its thermal state?

Pre-registered in FiniteDim_Model_Construction §10a before any run; on D(Y) (space "ccm", window
π(A_F)) in §10b, whose scoring was fixed after the window probe and before this run:
H error raw, mod P_q, and mod the full local blind span (primary). §10c: the fixed one-form window
W₁ = span(π(A_F) ∪ {a[D₀, b]}), D₀ = D(θ₀) from seed 900, KMS-only loss, primary = H error mod P_q,
umegaki reported raw and after the best P_q shift.

    data      τ = gibbs(H*, β), the thermal state of a teacher D* = D(θ*)
    loss      mean_{a,b∈W} |Tr τab − Tr τ b σ_θ(a)|²   (ℓ² surrogate of the IsEpsKMSOn defect)
    certified ε = max_{a,b∈W} |…|                        (the Lean predicate's bound)
    evaluated umegaki(τ, σ_θ), ‖H_θ − H*‖/‖H*‖, spec(D) error   (never seen by the loss)

The data state and the model are independent, so the defect is a real signal, not zero by theorem.
Recovery is judged on H, because θ ↦ −θ leaves H unchanged.

Run:  cd Atlas && .venv/bin/python -m spectral.identify [ccm|mixed|shipped] [pi|oneforms|ps]
"""
import sys

import torch

from . import admissible, recurrence, triple
from .triple import DTYPE


def reference_dirac(model: triple.AdmissibleDirac, seed: int = 900, h_max: float = 4.0) -> torch.Tensor:
    """D₀ for the one-form window (§10c): fixed, independent of teacher (101–103) and student (0–2)."""
    g = torch.Generator().manual_seed(seed)
    return model(recurrence.scaled_theta(model, torch.randn(model.dim, generator=g, dtype=DTYPE), h_max)).detach()


def umegaki_mod(tau, log_tau, H, P, beta, iters=200) -> float:
    """min_c umegaki(τ, gibbs(H + c·P)). Convex in c; the minimiser matches Tr σ_c P = Tr τ P, and
    Tr σ_c P is decreasing in c, so bisection on the moment."""
    target = float(triple._tr(tau @ P))
    def moment(c):
        sigma, _ = triple.gibbs(H + c * P, beta)
        return float(triple._tr(sigma @ P))
    lo, hi = -1.0, 1.0
    while moment(lo) < target:
        lo *= 2
    while moment(hi) > target:
        hi *= 2
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if moment(mid) > target else (lo, mid)
    _, log_sigma = triple.gibbs(H + 0.5 * (lo + hi) * P, beta)
    return float(triple.umegaki(tau, log_tau, log_sigma))


def teacher(model: triple.AdmissibleDirac, seed: int, beta: float, h_max: float = 4.0):
    g = torch.Generator().manual_seed(seed)
    theta = recurrence.scaled_theta(model, torch.randn(model.dim, generator=g, dtype=DTYPE), h_max)
    H = triple.hamiltonian(model(theta))
    tau, log_tau = triple.gibbs(H, beta)
    return theta, H, tau.detach(), log_tau.detach()


def local_identifiability(model, theta_star, tau, beta, rel_tol=1e-8) -> dict:
    """Rank of ∂(defect matrix)/∂θ at θ*, the gauge of θ ↦ H, how the kernel sits against the
    twisted-pairing radical, and the blind span in H-space (an orthonormal basis of flattened dH)."""
    def defect(theta):
        H = triple.hamiltonian(model(theta))
        return triple.kms_defect_matrix(tau, H, beta, model.W).reshape(-1)

    J = torch.autograd.functional.jacobian(defect, theta_star)            # (|W|², dim)
    _, s, Vh = torch.linalg.svd(J)
    rank = int((s > rel_tol * s[0]).sum())
    kernel = Vh[rank:].T                                                  # (dim, dim − rank)
    JH = torch.autograd.functional.jacobian(lambda t: triple.hamiltonian(model(t)).reshape(-1), theta_star)
    sH = torch.linalg.svdvals(JH)
    rank_H = int((sH > rel_tol * sH[0]).sum())
    U, sb, _ = torch.linalg.svd(JH @ kernel, full_matrices=False) if kernel.shape[1] else (None, None, None)
    blind = U[:, sb > rel_tol * sH[0]] if kernel.shape[1] else JH[:, :0]  # (64², rank_H − rank)
    w, V = torch.linalg.eigh(model.G)
    radical = V[:, w.abs() <= 1e-9]
    out = {"rank": rank, "rank_H": rank_H, "sv_max": float(s[0]), "sv_min": float(s[-1]),
           "kernel_dim": kernel.shape[1], "blind": blind, "radical_dim": radical.shape[1]}
    if kernel.shape[1]:
        cos = torch.linalg.svdvals(kernel.T @ radical)                    # principal-angle cosines
        out["kernel_in_radical"] = int((cos > 1 - 1e-8).sum())
    return out


def error_modulo(E: torch.Tensor, span: torch.Tensor, scale: torch.Tensor) -> float:
    """‖E − proj_span E‖ / scale, span an orthonormal basis of flattened operators (64², k)."""
    e = E.reshape(-1)
    return float((e - span @ (span.T @ e)).norm() / scale)


def train(model, theta_star, H_star, tau, log_tau, beta, init_seed, steps=2000, lr=0.02,
          quotients: dict | None = None, adam_eps: float = 1e-8, theta0: torch.Tensor | None = None) -> dict:
    """The pre-registered protocol is the defaults. adam_eps and theta0 (a warm start) exist only for the
    labelled post-hoc diagnostics (§10c): at W₁'s loss scale (~1e-11) the default eps is not negligible."""
    g = torch.Generator().manual_seed(init_seed)
    theta = (0.1 * torch.randn(model.dim, generator=g, dtype=DTYPE) if theta0 is None
             else theta0.clone()).requires_grad_(True)
    opt = torch.optim.Adam([theta], lr=lr, eps=adam_eps)
    history = []
    for step in range(steps + 1):
        H = triple.hamiltonian(model(theta))
        M = triple.kms_defect_matrix(tau, H, beta, model.W)
        loss = (M ** 2).mean()
        if step % 250 == 0 or step == steps:
            history.append((step, float(loss.detach()), float(M.detach().abs().max())))
            if step == steps:
                grad, = torch.autograd.grad(loss, theta, retain_graph=True)
        if step < steps:
            opt.zero_grad()
            loss.backward()
            opt.step()
    with torch.no_grad():
        H = triple.hamiltonian(model(theta))
        _, log_sigma = triple.gibbs(H, beta)
        eD, eD_star = torch.linalg.eigvalsh(model(theta)), torch.linalg.eigvalsh(model(theta_star))
        theta_err = min((theta - theta_star).norm(), (theta + theta_star).norm()) / theta_star.norm()
        return {
            "eps": float(triple.kms_defect(tau, H, beta, model.W)),
            "umegaki": float(triple.umegaki(tau, log_tau, log_sigma)),
            "H_err": float((H - H_star).norm() / H_star.norm()),
            "H_err_mod": {k: error_modulo(H - H_star, span, H_star.norm()) for k, span in (quotients or {}).items()},
            "umegaki_mod_Pq": umegaki_mod(tau, log_tau, H, torch.as_tensor(admissible.quark_projector(), dtype=DTYPE), beta),
            "lambda_max": float(torch.linalg.eigvalsh(H)[-1]),
            "grad_norm": float(grad.norm()),
            "theta": theta.detach().clone(),
            "spec_err": float((eD - eD_star).abs().max()),
            "theta_err_upto_sign": float(theta_err),
            "pairing": triple.twisted_pairing_logs(theta, model.G),
            "history": history,
        }


def data_log(tau: torch.Tensor) -> torch.Tensor:
    """log τ from the DATA alone (eigendecomposition of the data state, no teacher knowledge, no gradient)."""
    with torch.no_grad():
        w, V = torch.linalg.eigh(tau)
        return (V * torch.log(w)) @ V.T


def continuation_path(tau: torch.Tensor, eta: float = 0.1, stages: int = 20) -> list:
    """The data's β-path τ_s = τ^s / Tr τ^s = gibbs(H*, sβ): the v1 recurrence's states from L₀ = 0 driven by
    the data's own log (L_t = s_t log τ, s_t = 1 − (1−η)^t), then s = 1. Returns [(s, τ_s), …] (§10h)."""
    log_tau = data_log(tau)
    out = []
    for t in list(range(1, stages + 1)) + [None]:
        s = 1.0 if t is None else 1.0 - (1.0 - eta) ** t
        rho, _ = recurrence.normalized_state(s * log_tau)
        out.append((s, rho.detach()))
    return out


def train_continuation(model, theta_star, H_star, tau, log_tau, beta, init_seed, eta=0.1, stages=20,
                       steps_per_stage=100, lr=0.02, quotients: dict | None = None, final_steps: int | None = None) -> dict:
    """§10h: fit KMS(τ_s, H_θ, sβ) stage by stage along the data's β-path, warm-starting each stage.
    The loss at stage s is mean((M_s / s)²), identical to the protocol's at s = 1. final_steps (post-hoc only)
    lengthens the s = 1 stage."""
    g = torch.Generator().manual_seed(init_seed)
    theta = (0.1 * torch.randn(model.dim, generator=g, dtype=DTYPE)).requires_grad_(True)
    opt = torch.optim.Adam([theta], lr=lr)
    history = []
    for s, tau_s in continuation_path(tau, eta, stages):
        n_steps = final_steps if (s == 1.0 and final_steps is not None) else steps_per_stage
        for _ in range(n_steps):
            M = triple.kms_defect_matrix(tau_s, triple.hamiltonian(model(theta)), s * beta, model.W) / s
            loss = (M ** 2).mean()
            opt.zero_grad()
            loss.backward()
            opt.step()
        with torch.no_grad():
            H = triple.hamiltonian(model(theta))
            history.append((round(s, 4), float(loss), float((H - H_star).norm() / H_star.norm())))
    with torch.no_grad():
        H = triple.hamiltonian(model(theta))
        _, log_sigma = triple.gibbs(H, beta)
        return {
            "eps": float(triple.kms_defect(tau, H, beta, model.W)),
            "umegaki": float(triple.umegaki(tau, log_tau, log_sigma)),
            "H_err": float((H - H_star).norm() / H_star.norm()),
            "H_err_mod": {k: error_modulo(H - H_star, span, H_star.norm()) for k, span in (quotients or {}).items()},
            "lambda_max": float(torch.linalg.eigvalsh(H)[-1]),
            "theta": theta.detach().clone(),
            "history": history,
        }


def main(teachers=(101, 102, 103), inits=(0, 1, 2), beta=1.0, space="ccm", window="pi", d0_seed=900) -> None:
    model = triple.AdmissibleDirac(space=space)
    if window in ("oneforms", "ps"):
        D0 = reference_dirac(model, d0_seed).numpy()
        alg = admissible.pati_salam_action() if window == "ps" else None
        model = triple.AdmissibleDirac(space=space, window=admissible.one_form_window(admissible.load(space), D0, algebra=alg))
        print(f"one-form window {'W_PS (A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄)' if alg is not None else 'W₁ (A_F)'} from D₀ (seed {d0_seed})")
    Pq = torch.as_tensor(admissible.quark_projector(), dtype=DTYPE).reshape(-1, 1)
    print(f"space {model.space}   grading {model.grading}   window {model.window} |W| = {model.W.shape[0]}   "
          f"parameters = {model.dim}   β = {beta}\n")
    for ts in teachers:
        theta_star, H_star, tau, log_tau = teacher(model, ts, beta)
        loc = local_identifiability(model, theta_star, tau, beta)
        star = triple.twisted_pairing_logs(theta_star, model.G)
        radical = (" (G ≡ 0: the radical is everything)" if loc["radical_dim"] == model.dim
                   else f" (in radical: {loc['kernel_in_radical']})" if loc["kernel_dim"] else "")
        print(f"teacher {ts}:  local rank {loc['rank']}/{model.dim}  rank ∂H {loc['rank_H']}  "
              f"kernel {loc['kernel_dim']}{radical}  blind span {loc['blind'].shape[1]}"
              f"   σ ∈ [{loc['sv_min']:.2e}, {loc['sv_max']:.2e}]   Q(θ*) = {star['Q']:+.3f}")
        quotients = {"P_q": Pq / Pq.norm(), "blind": loc["blind"]}
        for s in inits:
            r = train(model, theta_star, H_star, tau, log_tau, beta, s, quotients=quotients)
            print(f"   init {s}:  ε {r['eps']:.2e}   umegaki {r['umegaki']:.2e} (mod P_q {r['umegaki_mod_Pq']:.2e})"
                  f"   H err {r['H_err']:.2e}  mod P_q {r['H_err_mod']['P_q']:.2e}  mod blind {r['H_err_mod']['blind']:.2e}"
                  f"   spec err {r['spec_err']:.2e}   λmax(H) {r['lambda_max']:.2f}")
        print()


if __name__ == "__main__":
    main(space=sys.argv[1] if len(sys.argv) > 1 else "ccm", window=sys.argv[2] if len(sys.argv) > 2 else "pi")
