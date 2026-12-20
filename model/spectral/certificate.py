"""Uniqueness certificate on the Pati–Salam window W_PS (build plan §10g), before β-continuation.

Variable space: H ∈ L + ℝ1, L = span{½{Eᵢ, Eⱼ}} over the D(Y) basis. Every D(θ)² = Σ Xᵢⱼ EᵢEⱼ with X = θθᵀ,
so H is linear in X, ±D collapses, and uniqueness is judged in H-space (the gauge orbit maps to distinct X
with the same H).

Step 1, stationarity:  Tr(τ[H, a]) = Tr(H [a, τ]) = 0 for every a ∈ W. Linear equalities, solved by SVD.
Step 2, energy–entropy balance (Araki–Sewell), for the Gibbs state τ of H at β:
        scalar:  β Tr(H (aτa* − τa*a)) ≥ u log(u/v),   u = Tr(τa*a), v = Tr(τaa*)
        matrix:  β C(H) ⪰ D_op(A‖B) = A^½ log(A^½ B⁻¹ A^½) A^½  over the whole window span, with
                 A = [ω(aₖ*aₗ)], B = [ω(aₗaₖ*)], C(H) = [ω(aₖ*[H, aₗ])].
        Since τ is DATA, A, B and D_op are constant matrices and the matrix EEB is an ordinary LMI in H
        (no operator-relative-entropy cone needed). The sampled scalar version cannot certify: it is
        semi-infinite, and its unbounded directions were sampling artifacts (§10g results).
        Relaxation X ⪰ 0 (conv{D(θ)²}). Certificate = the feasible set has zero extent in H-space.
Step 3: test the KMS-defect zeros and stuck points against Steps 1–2 (a KMS zero need not satisfy EEB).

Run:  cd Atlas && PYTHONPATH=. .venv/bin/python -m spectral.certificate
"""
import numpy as np
import torch

from . import admissible, identify, triple
from .triple import DTYPE

BETA = 1.0


def variable_space(E: np.ndarray):
    """The products EᵢEⱼ (i ≤ j, symmetrised) and 1, with the index pairs; and an orthonormal basis of
    their span (for the SVD steps)."""
    pairs = [(i, j) for i in range(len(E)) for j in range(i, len(E))]
    prods = [0.5 * (E[i] @ E[j] + E[j] @ E[i]) for i, j in pairs]
    gens = np.stack(prods + [np.eye(E.shape[-1])])
    _, s, Vh = np.linalg.svd(gens.reshape(len(gens), -1), full_matrices=False)
    onb = Vh[s > 1e-10 * s[0]].reshape(-1, *E.shape[1:])
    return pairs, gens, onb


def stationarity_kernel(onb, tau, W, rel_tol=1e-9):
    """{H ∈ span(onb) : Tr(H [a, τ]) = 0 ∀ a ∈ W}, as coefficient vectors in onb."""
    Q = np.stack([a @ tau - tau @ a for a in W])                        # (|W|, 64, 64)
    S = np.einsum("wab,kba->wk", Q, onb)                                # Tr(H_k Q_w)
    _, s, Vh = np.linalg.svd(S)
    r = int((s > rel_tol * s[0]).sum())
    return Vh[r:].T, s


def commutant_dim(onb, H, rel_tol=1e-9):
    C = np.stack([(h @ H - H @ h).ravel() for h in onb], 1)
    s = np.linalg.svd(C, compute_uv=False)
    return len(onb) - int((s > rel_tol * s[0]).sum()), C


def eeb_data(tau, A):
    """For each a: Q_a = β(aτaᵀ − τaᵀa) and the right side r_a = u log(u/v) (real representation, a* = aᵀ)."""
    Q = BETA * (np.einsum("kab,bc,kdc->kad", A, tau, A) - np.einsum("ab,kcb,kcd->kad", tau, A, A))
    u = np.einsum("ab,kcb,kca->k", tau, A, A)                           # Tr(τ aᵀa)
    v = np.einsum("ab,kbc,kac->k", tau, A, A)                           # Tr(τ a aᵀ)
    return Q, u * np.log(u / v)


def sample_ops(W, n_random=2000, seed=0):
    rng = np.random.default_rng(seed)
    R = np.tensordot(rng.standard_normal((n_random, len(W))), W, 1)
    R /= np.linalg.norm(R.reshape(n_random, -1), axis=1)[:, None, None]
    return np.concatenate([W, R])


def eeb_slack(H, Q, r):
    return np.einsum("ab,kba->k", H, Q) - r


def sdp_extent(E, tau, W, H_star, n_dirs=50, seed=1, eq_tol=1e-9, shift=False):
    """Step 2: min/max of random linear functionals of H over {X ⪰ 0 : stationarity, sampled EEB}.

    No shift by default: both constraint families are invariant under H → H + c·1 (a Gibbs state does not
    see the shift), so a free shift makes every trace-carrying direction unbounded. The model has none:
    H = D(θ)² exactly."""
    import cvxpy as cp
    n = len(E)
    P = np.einsum("iab,jbc->ijac", E, E)                                # EᵢEⱼ
    A = sample_ops(W)
    Q, r = eeb_data(tau, A)
    Qs = np.stack([a @ tau - tau @ a for a in W])
    # coefficient tensors: Tr(EᵢEⱼ Q) and Tr(1·Q) for every constraint
    cQ = np.einsum("ijab,kba->kij", P, Q)
    cQs = np.einsum("ijab,kba->kij", P, Qs)
    tQ, tQs = np.einsum("kaa->k", Q), np.einsum("kaa->k", Qs)
    X = cp.Variable((n, n), PSD=True)
    s = cp.Variable() if shift else 0.0
    sym = lambda M: 0.5 * (M + np.transpose(M, (0, 2, 1)))
    cQ, cQs = sym(cQ), sym(cQs)
    # C symmetric ⇒ row- and column-major flattenings agree, so Tr(C X) = C.ravel() · vec(X)
    lin = lambda C, t: C.reshape(len(C), -1) @ cp.vec(X, order="F") + s * t
    cons = [lin(cQ, tQ) >= r - eq_tol, cp.abs(lin(cQs, tQs)) <= eq_tol]
    rng = np.random.default_rng(seed)
    scale = np.linalg.norm(H_star)
    extents = []
    for _ in range(n_dirs):
        Cdir = rng.standard_normal(H_star.shape)
        Cdir = 0.5 * (Cdir + Cdir.T)
        Cdir /= np.linalg.norm(Cdir)
        cX = np.einsum("ijab,ba->ij", P, Cdir)
        cX = 0.5 * (cX + cX.T)
        obj = cX.ravel() @ cp.vec(X, order="F") + s * np.trace(Cdir)
        vals = []
        for sense in (cp.Maximize, cp.Minimize):
            prob = cp.Problem(sense(obj), cons)
            prob.solve(solver=cp.CLARABEL)
            vals.append(prob.value)
        extents.append((vals[0] - vals[1]) / scale)
    return np.array(extents), prob.status


def recession_direction(E, tau, W, eq_tol=1e-9):
    """A direction dH = Σ Xᵢⱼ EᵢEⱼ (X ⪰ 0, Tr dH = 1) with Tr(dH Q_a) ≥ 0 for every sampled a and the
    stationarity equalities: if one exists, the EEB-feasible set is unbounded along it."""
    import cvxpy as cp
    n = len(E)
    P = np.einsum("iab,jbc->ijac", E, E)
    Q, _ = eeb_data(tau, sample_ops(W))
    Qs = np.stack([a @ tau - tau @ a for a in W])
    sym = lambda M: 0.5 * (M + np.transpose(M, (0, 2, 1)))
    cQ, cQs = sym(np.einsum("ijab,kba->kij", P, Q)), sym(np.einsum("ijab,kba->kij", P, Qs))
    tr = np.einsum("ijaa->ij", P)
    X = cp.Variable((n, n), PSD=True)
    v = cp.vec(X, order="F")
    prob = cp.Problem(cp.Maximize(cp.min(cQ.reshape(len(cQ), -1) @ v)),
                      [cp.abs(cQs.reshape(len(cQs), -1) @ v) <= eq_tol, (0.5 * (tr + tr.T)).ravel() @ v == 1])
    prob.solve(solver=cp.CLARABEL)
    return prob.value, X.value


def _psd_fn(M, f):
    w, V = np.linalg.eigh(0.5 * (M + M.T))
    return (V * f(w)) @ V.T


def d_op(A, B):
    """Operator relative entropy D_op(A‖B) = A^½ log(A^½ B⁻¹ A^½) A^½ (orientation verified at the teacher)."""
    Ah = _psd_fn(A, np.sqrt)
    return Ah @ _psd_fn(Ah @ _psd_fn(B, lambda w: 1 / w) @ Ah, np.log) @ Ah


def eeb_matrices(tau, W):
    A = np.einsum("ab,kcb,lca->kl", tau, W, W)                          # ω(aₖᵀ aₗ)
    B = np.einsum("ab,lbc,kac->kl", tau, W, W)                          # ω(aₗ aₖᵀ)
    return A, B, d_op(A, B)


def C_of(H, tau, W):
    comm = np.einsum("ab,lbc->lac", H, W) - np.einsum("lab,bc->lac", W, H)
    C = BETA * np.einsum("ab,kcb,lca->kl", tau, W, comm)                # β ω(aₖᵀ [H, aₗ])
    return 0.5 * (C + C.T)


def matrix_eeb_feasible_set(E, tau, W, H_star, n_random=20, seed=1, tol=1e-9, solver="CLARABEL"):
    """Step 2 (matrix EEB): extent of {H ∈ cone : stationarity, β C(H) ⪰ D_op} MODULO 1.

    The identity lies in L (the sector projectors sum to 1 and each is a multiple of some Eᵢ²) and in the
    cone, and both constraint families are exactly invariant under H → H + c·1 (a Gibbs state does not see
    it). So the set is unbounded along 1 and uniqueness can only hold mod 1. The class representative is
    fixed by Tr H = Tr H* (it selects the class, not information), and the extent is measured along the
    directions of L orthogonal to 1, relative to ‖H*‖."""
    import cvxpy as cp
    pairs, gens, onb = variable_space(E)
    one = np.eye(E.shape[-1]) / np.sqrt(E.shape[-1])
    rest = span_basis_of(np.stack([g - np.sum(g * one) * one for g in gens[:-1]]))
    Lb = np.concatenate([one[None], rest])                             # ONB of L, first vector ∝ 1
    _, _, Dop = eeb_matrices(tau, W)
    nrm = np.linalg.norm(Dop)
    Cq = [C_of(Lq, tau, W) / nrm for Lq in Lb]
    Sq = np.stack([np.einsum("wab,ba->w", np.stack([a @ tau - tau @ a for a in W]), Lq) for Lq in Lb], 1)
    _, sv, Vh = np.linalg.svd(Sq)
    S = Vh[:int((sv > 1e-9 * sv[0]).sum())]                            # independent stationarity rows
    n = len(E)
    T = np.stack([np.einsum("iab,jbc,ac->ij", E, E, Lq).ravel() for Lq in Lb])   # h_q = ⟨H(X), L_q⟩
    X = cp.Variable((n, n), PSD=True)
    h = T @ cp.vec(X, order="C")
    h_star = np.array([np.sum(Lq * H_star) for Lq in Lb])
    lmi = sum(h[q] * Cq[q] for q in range(len(Lb))) - Dop / nrm
    cons = [0.5 * (lmi + lmi.T) >> -tol * np.eye(len(W)), cp.abs(S @ h) <= tol * np.linalg.norm(S),
            h[0] == h_star[0]]
    rng = np.random.default_rng(seed)
    k = len(Lb) - 1
    dirs = [np.concatenate([[0.0], d]) for d in list(np.eye(k)) + [d / np.linalg.norm(d) for d in rng.standard_normal((n_random, k))]]
    ext, worst = [], 0.0
    scale = np.linalg.norm(h_star[1:])
    for c in dirs:
        vals = []
        for sense in (cp.Maximize, cp.Minimize):
            prob = cp.Problem(sense(c @ h), cons)
            prob.solve(solver=solver)
            vals.append(prob.value)
            worst = max(worst, np.linalg.norm(h.value[1:] - h_star[1:]) / scale)
        ext.append((vals[0] - vals[1]) / scale)
    return np.array(ext), worst, prob.status, len(S)


def span_basis_of(ops, tol=1e-10):
    _, s, Vh = np.linalg.svd(ops.reshape(len(ops), -1), full_matrices=False)
    return Vh[s > tol * s[0]].reshape(-1, *ops.shape[1:])


def dual_certificate(E, tau, W, H_star, kernel_tol=1e-9, solver="CLARABEL"):
    """Exact uniqueness test mod 1, with no slack.

    LMI(H) = βC(H) − D_op is affine in H and vanishes on its kernel K at H*. So every feasible
    H* + dH, of any size, has P_Kᵀ C(dH) P_K ⪰ 0, and the stationarity equalities give S·dH = 0. Let
    V = {dH ∈ L : dH ⊥ 1, S dH = 0}. By the semidefinite theorem of alternatives, the cone
    {v ∈ V : C_K(v) ⪰ 0} is {0} iff there is Z ≻ 0 (scaled to Z ⪰ I) with ⟨C_K(v), Z⟩ = 0 for all v ∈ V,
    provided C_K is injective on V. Such a Z certifies that the feasible set is {H*} mod 1, among ALL
    H ∈ L (the cone X ⪰ 0 is not even used). Returns (certified, dim K, dim V, injective, Z min eig)."""
    import cvxpy as cp
    pairs, gens, onb = variable_space(E)
    one = np.eye(E.shape[-1]) / np.sqrt(E.shape[-1])
    rest = span_basis_of(np.stack([g - np.sum(g * one) * one for g in gens[:-1]]))      # L ⊥ 1
    Qs = np.stack([a @ tau - tau @ a for a in W])
    Sr = np.stack([np.einsum("wab,ba->w", Qs, Lq) for Lq in rest], 1)                 # stationarity on L ⊥ 1
    _, sv, Vh = np.linalg.svd(Sr)
    r = int((sv > 1e-9 * sv[0]).sum())
    V = np.tensordot(Vh[r:], rest, 1)                                                 # basis of V
    _, _, Dop = eeb_matrices(tau, W)
    lmi_star = C_of(H_star, tau, W) - Dop
    w, U = np.linalg.eigh(lmi_star)
    K = U[:, np.abs(w) <= kernel_tol * max(1.0, np.abs(w).max())]
    CK = [K.T @ C_of(v, tau, W) @ K for v in V]
    flat = np.stack([c.ravel() for c in CK])
    sv_ck = np.linalg.svd(flat, compute_uv=False)
    injective = bool(sv_ck[-1] > 1e-6 * sv_ck[0])
    # The constraints ⟨C_K(v), Z⟩ = 0 depend only on span{C_K(v)}: replace them by an orthonormal basis of that
    # span (Frobenius), which fixes the conditioning (‖C_K(vⱼ)‖ ranged over 9e-5 … 2e-2 at teacher 101).
    _, _, Vf = np.linalg.svd(flat, full_matrices=False)
    CK = [0.5 * (r.reshape(c.shape) + r.reshape(c.shape).T) for r, c in zip(Vf, CK)]
    Z = cp.Variable((K.shape[1], K.shape[1]), PSD=True)
    cons = [Z >> np.eye(K.shape[1])] + [cp.trace(c @ Z) == 0 for c in CK]
    prob = cp.Problem(cp.Minimize(cp.trace(Z)), cons)
    prob.solve(solver=solver)
    ok = prob.status in ("optimal", "optimal_inaccurate")
    zmin = float(np.linalg.eigvalsh(Z.value).min()) if ok else float("nan")
    resid = max(abs(float(np.trace(c @ Z.value))) for c in CK) if ok else float("nan")
    return ok and injective, K.shape[1], len(V), injective, zmin, resid, prob.status


def check_point(H, tau, W, Dop, onb_stat):
    """Step 3 for one candidate H: stationarity residual and matrix-EEB minimum eigenvalue."""
    stat = max(abs(np.sum(H * (a @ tau - tau @ a).T)) for a in W)
    return stat, np.linalg.eigvalsh(C_of(H, tau, W) - Dop).min()


def main(teachers=(101, 102, 103), d0_seed=900):
    data = admissible.load("ccm")
    m = triple.AdmissibleDirac(data)
    E = admissible.dirac_basis(data)
    D0 = identify.reference_dirac(m, d0_seed).numpy()
    W = admissible.one_form_window(data, D0, algebra=admissible.pati_salam_action())
    pairs, gens, onb = variable_space(E)
    print(f"variable space L + ℝ1: {len(gens)} generators, span {len(onb)}   window W_PS: {len(W)} ops")
    for ts in teachers:
        th, Hs, tau, _ = identify.teacher(m, ts, BETA)
        Hs, tau = Hs.numpy(), tau.numpy()
        K, s = stationarity_kernel(onb, tau, W)
        comm, _ = commutant_dim(onb, Hs)
        span_K = np.tensordot(K.T, onb, 1)
        in_K = lambda X: np.linalg.norm(X.ravel() - span_K.reshape(len(span_K), -1).T @ np.linalg.lstsq(
            span_K.reshape(len(span_K), -1).T, X.ravel(), rcond=None)[0]) / np.linalg.norm(X)
        print(f"\nteacher {ts}:  Step 1  dim K_stat = {K.shape[1]}   dim (L+ℝ1) ∩ {{H*}}′ = {comm}"
              f"   H* ∈ K: {in_K(Hs) < 1e-8}   1 ∈ K: {in_K(np.eye(64)) < 1e-8}")
        Q, r = eeb_data(tau, sample_ops(W))
        sl = eeb_slack(Hs, Q, r)
        print(f"   EEB sanity at the teacher: min slack {sl.min():.2e} (must be ≥ 0)   at 0.8·H*: {eeb_slack(0.8 * Hs, Q, r).min():.2e}"
              f"   at 1.25·H*: {eeb_slack(1.25 * Hs, Q, r).min():.2e}")
        if K.shape[1] > 2:
            ext, worst, status, nS = matrix_eeb_feasible_set(E, tau, W, Hs)
            print(f"   Step 2  matrix-EEB SDP ({status}; {nS} independent stationarity row(s)): extent / ‖H*‖ over 26 directions:"
                  f" max {ext.max():.2e}, median {np.median(ext):.2e};  farthest optimum from H*: {worst:.2e}")


if __name__ == "__main__":
    main()
