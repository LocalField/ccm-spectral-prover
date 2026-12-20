"""§10h: β-continuation along the data's own β-path, with the matrix-EEB acceptance test on every endpoint.

The data path τ_s = τ^s / Tr τ^s = gibbs(H*, sβ) is built from the data state alone (its matrix log) and is the
v1 recurrence's path from L₀ = 0. Primary window W_PS (A_PS one-forms); secondary W₁ (A_F one-forms), where
teacher 101 has an exact second root (§10c).

Run:  cd Atlas && PYTHONPATH=. .venv/bin/python -m spectral.continuation
"""
import numpy as np
import torch

from . import admissible, certificate, identify, triple
from .triple import DTYPE

BETA = 1.0


def eeb_accept(H, tau, W, Dop, tol=1e-9):
    """Matrix-EEB acceptance (§10g): min eig(βC(H) − D_op) ≥ −tol·‖D_op‖ and stationarity residual ≤ tol."""
    me = float(np.linalg.eigvalsh(certificate.C_of(H, tau, W) - Dop).min())
    stat = max(abs(float(np.sum(H * (a @ tau - tau @ a).T))) for a in W)
    return (me >= -tol * np.linalg.norm(Dop) and stat <= tol), me, stat


def main(teachers=(101, 102, 103), inits=(0, 1, 2)):
    data = admissible.load("ccm")
    m0 = triple.AdmissibleDirac(data)
    D0 = identify.reference_dirac(m0, 900).numpy()
    windows = {"W_PS": admissible.one_form_window(data, D0, algebra=admissible.pati_salam_action()),
               "W₁": admissible.one_form_window(data, D0)}
    Pq = torch.as_tensor(admissible.quark_projector(), dtype=DTYPE).reshape(-1, 1)
    q = {"P_q": Pq / Pq.norm()}
    # sanity: the data path is the teacher's Gibbs path (checked once; the run itself never uses H*)
    th, Hs, tau, _ = identify.teacher(m0, 101, BETA)
    s, tau_s = identify.continuation_path(tau)[4]
    print(f"sanity: ‖τ_s − gibbs(H*, sβ)‖ at s = {s:.3f}: {float((tau_s - triple.gibbs(Hs, s * BETA)[0]).norm()):.1e}")
    for wname, W in windows.items():
        m = triple.AdmissibleDirac(data, window=W)
        print(f"\n=== window {wname} (|W| = {len(W)}) ===")
        for ts in teachers:
            th, Hs, tau, log_tau = identify.teacher(m, ts, BETA)
            tau_np = tau.numpy()
            Dops = {k: certificate.eeb_matrices(tau_np, Wk)[2] for k, Wk in windows.items()}
            for init in inits:
                r = identify.train_continuation(m, th, Hs, tau, log_tau, BETA, init, quotients=q)
                H = triple.hamiltonian(m(r["theta"])).detach().numpy()
                acc = {k: eeb_accept(H, tau_np, windows[k], Dops[k]) for k in ("W_PS", wname) if True}
                accs = "   ".join(f"EEB[{k}] {'ACCEPT' if a[0] else 'reject'} (min eig {a[1]:+.1e})" for k, a in acc.items())
                print(f"teacher {ts} init {init}: ε {r['eps']:.2e}  umegaki {r['umegaki']:.2e}  H err {r['H_err']:.2e}"
                      f" (mod P_q {r['H_err_mod']['P_q']:.2e})  λmax {r['lambda_max']:.2f}   {accs}", flush=True)
                print(f"   path (s, loss, H err): {[h for h in r['history'][::5]] + [r['history'][-1]]}", flush=True)


if __name__ == "__main__":
    main()
