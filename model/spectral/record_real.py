"""Exact checkpoint records for the real form M_N(ℝ) ⊗ A_F of fuzzy (0,4) × F (format "ccm-fuzzy-real-record/1").

The complex record (record.py, format 2) does not carry over. The real form has its own carrier, Higgs carrier and
covariance theorems (lean/CCM/Fuzzy/RealCovariance.lean, RealHiggs.lean), and this record stores coordinates for exactly
those spaces. Every number is an exact rational "p/q". The 24 algebra generators are the frozen π_F basis, in the order
(λ ∈ {1, i}) ⊕ (q ∈ {1, i, j, k}) ⊕ (18 colour units), and every vector below is a rational vector over them.

Stored tuple, per μ:
    L_μ        N(N−1)/2 rationals, the entries L_ij (i < j) of a real antisymmetric N × N matrix (the Barrett–Glaser
               variable; real antisymmetric matrices are traceless, so no trace condition is needed)
    A_μ upper  for each pair i < j, 22 coordinates of the unimodular part of M_ij in `basis.upper`
    A_μ diag   for each i, 12 coordinates of the unimodular part of M_ii in `basis.diag`
    τ_μ        N(N+1)/2 rationals τ_ij (i ≤ j): the imaginary symmetric trace part, Tr_{H_F} A_μ = i·τ_μ exactly
and once
    θ          10 rationals
    φ          N × N quaternions (re, i, j, k), the doublet coordinates φ ∈ M_N(ℝ) ⊗ ℍ
It defines

    M_ij = Σ_r c_r·upper_r + τ_ij·w (i < j),   M_ii = Σ_r d_r·diag_r + τ_ii·w,   M_ji = −★M_ij
    A_μ = ψ(M) = Σ_ij (E_ij ⊗ 1_N) ⊗ π_F(M_ij)          (anti-Hermitian, in the real carrier)
    ∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹
    H   = Ψ(φ^†, φ) = Σ_ij (E_ij ⊗ 1_N) ⊗ Ω(φ^†_ij, φ_ij),   (φ^†)_ij = (φ_ji)*
    Φ   = 1 ⊗ D_F(θ) + H + J H J⁻¹,   D_A = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ

with Ω(q₁, q₂) ℝ-linear and fixed by π_F(a)[D_F(θ), π_F(b)] = Ω(P₁(a, b), P₂(a, b)) (Lean `oneForm_F`):
Ω(q, 0) = π_F(1_ℂ)[D_F, π_F(q)],  Ω(0, q) = π_F(1_ℍ)[D_F, π_F(−q)] — the generators used in Lean's `PsiH_mem`.

Lean referents: the field space is `real_DA_gauge_covariance` (A ∈ realAlg) and `higgsPhi_model` (H = H(φ) lands in the
real Higgs carrier, is Hermitian, fills its Hermitian part, and φ is faithful when one of Y_ν, Y_e, Y_u, Y_d ≠ 0).
The (L, A) coordinates for ∇ are proved exact in `ModelBridge.lean` (`recNab_injective`, `recNab_surjective`).

The trace of A. Tr_{H_F} A_μ = Σ_ij trF(M_ij) E_ij is anti-Hermitian, so it splits as (real antisymmetric) + i·(real
symmetric).
  * Real antisymmetric part: L(X) ⊗ 1_F + J(L(X) ⊗ 1_F)J⁻¹ = ad(X) ⊗ 1 for X real antisymmetric, and L(X) ⊗ 1_F = ψ(X·1),
    so this part is a shift of L. The record fixes it to 0: every basis vector has Re Tr π_F = 0. This is what makes
    (L, A) ↦ ∇ injective.
  * Imaginary symmetric part i·τ_μ, τ_μ ∈ Sym(N): N(N+1)/2 genuine directions (the unimodular cut of the real form;
    RealForm.lean `finrank_skewRealU`). They are stored as their own coordinates τ_μ. `basis.upper` and `basis.diag` are
    exact bases of {Re Tr = Im Tr = 0} and {★v = −v, Im Tr = 0}, from the rational nullspace, and w = (i/4, 0, 0)
    (Tr π_F(w) = i) carries τ. So `unimodular[μ]` ⟺ τ_μ = 0 is exact, and `record_fields(..., unimodular=True)` fits
    inside the unimodular subspace, with τ = 0 exactly and the residual reported.
    ⚠ τ_μ = 0 is not gauge-invariant for N ≥ 2 (prereg §12.6, `UnimodularGauge.lean`); tr τ_μ = 0 is.
Coordinate count per μ: N(N−1)/2 + 22·N(N−1)/2 + 12N + N(N+1)/2 = 12N² + N, the real carrier's dimension. A + JAJ⁻¹
is injective on it (no J-kernel in the real form), so the record is a coordinate system for ∇, not an
over-parametrisation.

Fitting a float configuration to this tuple is a least-squares solve (`fit_residual` in meta). The stored rationals are
the float solution's exact dyadic values, and the tuple, not the float D, defines what is reported.
"""
from fractions import Fraction
import json

import numpy as np
import torch

from . import fuzzy
from .record import q, unq

CT = torch.complex128
FORMAT = "ccm-fuzzy-real-record/1"
N_GEN = 24
I_ONE, I_QUAT = 0, 2                 # π_F index of λ = 1 (ℂ part) and of the quaternion units 1, i, j, k (2..5)


# ---------------------------------------------------------------- exact linear algebra over ℚ
def rational_nullspace(rows) -> list:
    """An exact basis of {v ∈ ℚⁿ : R v = 0}, from the reduced row echelon form of R (rows of Fractions/ints)."""
    R = [[Fraction(x) for x in r] for r in rows]
    n = len(R[0]) if R else 0
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        s = R[r][c]
        R[r] = [x / s for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [a - f * b for a, b in zip(R[i], R[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(n) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def _gauss_int(Z: torch.Tensor) -> np.ndarray:
    """A Gaussian-integer matrix as (real, imag) int64 arrays, checked exact."""
    Z = Z.resolve_conj().resolve_neg()
    R, I = Z.real.numpy(), Z.imag.numpy()
    re, im = np.rint(R).astype(np.int64), np.rint(I).astype(np.int64)
    assert np.array_equal(re, R) and np.array_equal(im, I)
    return np.stack([re, im])


def _int_coords(piF: torch.Tensor, Z: torch.Tensor) -> list:
    """Integer coordinates of Z in the 24 generators, verified exactly (Z and the generators are in ℤ[i])."""
    B = torch.cat([piF.reshape(N_GEN, -1).real, piF.reshape(N_GEN, -1).imag], 1).T
    z = torch.cat([Z.reshape(-1).real, Z.reshape(-1).imag])
    c = torch.linalg.lstsq(B, z.reshape(-1, 1), driver="gelsd").solution.reshape(-1)
    ci = [int(round(float(x))) for x in c]
    G = np.stack([_gauss_int(p) for p in piF])                     # (24, 2, 32, 32)
    assert np.array_equal(np.tensordot(np.array(ci, dtype=np.int64), G, 1), _gauss_int(Z))
    return ci


class RealFrame:
    """The exact data the record refers to: ★ on A_F, Re Tr π_F, 1_{A_F}, and the two bases (all over ℚ)."""

    def __init__(self, P: fuzzy.FuzzyProduct):
        piF = P.piF
        self.star = [_int_coords(piF, g.conj().T) for g in piF]     # star[k] = coordinates of π_F(e_k)^*
        self.trace = [(int(round(float(torch.trace(g).real))), int(round(float(torch.trace(g).imag)))) for g in piF]
        self.one = _int_coords(piF, torch.eye(32, dtype=CT))
        S = [[Fraction(self.star[k][l]) for k in range(N_GEN)] for l in range(N_GEN)]   # S[l][k]
        t_re, t_im = [t[0] for t in self.trace], [t[1] for t in self.trace]
        skew_rows = [[S[l][k] + (1 if l == k else 0) for k in range(N_GEN)] for l in range(N_GEN)]
        self.upper = rational_nullspace([t_re, t_im])
        self.diag = rational_nullspace(skew_rows + [t_im])
        self.w = [Fraction(0)] * N_GEN
        self.w[1] = Fraction(1, t_im[1])                               # λ = i/4: skew, Re Tr = 0, Im Tr = 1
        assert len(self.upper) == 22 and len(self.diag) == 12
        assert self.star_vec(self.w) == [-x for x in self.w] and self.trF(self.w) == (0, 1)

    def as_dict(self) -> dict:
        return {"upper": [[q(x) for x in v] for v in self.upper], "diag": [[q(x) for x in v] for v in self.diag],
                "w": [q(x) for x in self.w]}

    def star_vec(self, v):
        """★ in generator coordinates (exact if v is)."""
        return [sum(v[k] * self.star[k][l] for k in range(N_GEN)) for l in range(N_GEN)]

    def trF(self, v):
        """Tr π_F(Σ v_k e_k) as an exact pair (Re, Im)."""
        return (sum(v[k] * self.trace[k][0] for k in range(N_GEN)), sum(v[k] * self.trace[k][1] for k in range(N_GEN)))


# ---------------------------------------------------------------- the operators the tuple names
def pairs(N: int):
    return [(i, j) for i in range(N) for j in range(i + 1, N)]


def piF_of(P: fuzzy.FuzzyProduct, v) -> torch.Tensor:
    return torch.einsum("k,kab->ab", torch.tensor([float(x) for x in v], dtype=CT), P.piF)


def tri(N: int):
    """The index pairs i ≤ j of τ, row-major."""
    return [(i, j) for i in range(N) for j in range(i, N)]


def matrices_M(F: RealFrame, N: int, up, dg, tau) -> list:
    """M ∈ M_N(A_F) (generator coordinates, exact) from the coordinates of one A_μ."""
    t = dict(zip(tri(N), tau))
    M = [[None] * N for _ in range(N)]
    for (i, j), c in zip(pairs(N), up):
        M[i][j] = [sum(c[r] * F.upper[r][k] for r in range(22)) + t[i, j] * F.w[k] for k in range(N_GEN)]
        M[j][i] = [-x for x in F.star_vec(M[i][j])]
    for i in range(N):
        M[i][i] = [sum(dg[i][r] * F.diag[r][k] for r in range(12)) + t[i, i] * F.w[k] for k in range(N_GEN)]
    return M


def psi(P: fuzzy.FuzzyProduct, M) -> torch.Tensor:
    from .record import assemble
    return assemble(P.N, [[piF_of(P, M[i][j]) for j in range(P.N)] for i in range(P.N)])


def real_L(N: int, entries) -> torch.Tensor:
    L = torch.zeros(N, N, dtype=CT)
    for (i, j), x in zip(pairs(N), entries):
        L[i, j], L[j, i] = float(x), -float(x)
    return L


def omega_basis(P: fuzzy.FuzzyProduct, theta) -> torch.Tensor:
    """(8, 32, 32): Ω(e_k, 0), k = 0..3, then Ω(0, e_k), from the algebra elements of Lean's `PsiH_mem`."""
    DF = P.D_F(theta)
    com = lambda b: DF @ b - b @ DF
    Q = P.piF[I_QUAT:I_QUAT + 4]
    return torch.stack([P.piF[I_ONE] @ com(Q[k]) for k in range(4)] + [P.piF[I_QUAT] @ com(-Q[k]) for k in range(4)])


def omega(Om: torch.Tensor, q1, q2) -> torch.Tensor:
    return torch.einsum("k,kab->ab", torch.tensor([float(x) for x in list(q1) + list(q2)], dtype=CT), Om)


def qconj(x):
    return [x[0], -x[1], -x[2], -x[3]]


def higgs_phi(P: fuzzy.FuzzyProduct, Om: torch.Tensor, phi) -> torch.Tensor:
    """H(φ) = Σ_ij (E_ij ⊗ 1_N) ⊗ Ω(φ^†_ij, φ_ij) (Lean `higgsPhi`)."""
    from .record import assemble
    N = P.N
    return assemble(N, [[omega(Om, qconj(phi[j][i]), phi[i][j]) for j in range(N)] for i in range(N)])


# ---------------------------------------------------------------- tuple → D_A
def trace_im(F: RealFrame, M) -> list:
    """Im Tr_{H_F} ψ(M), exactly (= τ when M comes from `matrices_M`)."""
    N = len(M)
    return [[F.trF(M[i][j])[1] for j in range(N)] for i in range(N)]


def _parse(rec: dict):
    f = lambda t: [unq(x) for x in t]
    L = [f(Lm) for Lm in rec["L"]]
    A_up = [[f(c) for c in Am] for Am in rec["A_upper"]]
    A_dg = [[f(c) for c in Am] for Am in rec["A_diag"]]
    tau = [f(t) for t in rec["tau"]]
    phi = [[f(x) for x in row] for row in rec["phi"]]
    return f(rec["theta"]), L, A_up, A_dg, tau, phi


def fields_from_record(P: fuzzy.FuzzyProduct, rec: dict, F: RealFrame | None = None):
    """(∇_μ, Φ) as defined by the stored tuple, evaluated in float64. Checks the frame, Tr_{H_F} A_μ = i·τ_μ and the
    unimodular flags exactly."""
    assert rec["format"] == FORMAT and rec["N"] == P.N and P.real
    F = RealFrame(P) if F is None else F
    assert rec["basis"] == F.as_dict()
    theta, L, A_up, A_dg, tau, phi = _parse(rec)
    assert rec["unimodular"] == [all(x == 0 for x in t) for t in tau]
    th = torch.tensor([float(t) for t in theta], dtype=torch.float64)
    nab = []
    for mu in range(4):
        M = matrices_M(F, P.N, A_up[mu], A_dg[mu], tau[mu])
        ti = trace_im(F, M)
        assert all(ti[i][j] == t and ti[j][i] == t for (i, j), t in zip(tri(P.N), tau[mu]))
        assert all(F.trF(M[i][j])[0] == 0 for i in range(P.N) for j in range(P.N))
        A = psi(P, M)
        nab.append(torch.kron(P.ad(real_L(P.N, L[mu])), P.IF) + A + P.J_conj(A, P.U_MF))
    H = higgs_phi(P, omega_basis(P, th), phi)
    Phi = torch.kron(P.IM, P.D_F(th)) + H + P.J_conj(H, P.U_MF)
    return nab, Phi


# ---------------------------------------------------------------- float fields → tuple
def layout(N: int, unimodular: bool = False):
    """Sizes of the coordinate blocks of one ∇_μ: (L, upper, diag, τ)."""
    nP = len(pairs(N))
    return nP, 22 * nP, 12 * N, 0 if unimodular else len(tri(N))


def split_coords(N: int, c, unimodular: bool = False):
    nL, nU, nD, nT = layout(N, unimodular)
    nP = len(pairs(N))
    L = c[:nL]
    up = [c[nL + 22 * p: nL + 22 * (p + 1)] for p in range(nP)]
    dg = [c[nL + nU + 12 * i: nL + nU + 12 * (i + 1)] for i in range(N)]
    tau = c[nL + nU + nD:] if nT else [Fraction(0)] * len(tri(N))
    return L, up, dg, tau


def gauge_design(P: fuzzy.FuzzyProduct, F: RealFrame, unimodular: bool = False) -> torch.Tensor:
    """The ∇-operator of each unit coordinate, in the order of `layout` (12N² + N of them; 12N² + N − N(N+1)/2 if
    unimodular)."""
    N = P.N
    n = sum(layout(N, unimodular))
    ops = []
    for e in range(n):
        L, up, dg, tau = split_coords(N, [1 if k == e else 0 for k in range(n)], unimodular)
        A = psi(P, matrices_M(F, N, up, dg, tau))
        ops.append(torch.kron(P.ad(real_L(N, L)), P.IF) + A + P.J_conj(A, P.U_MF))
    return torch.stack(ops)


def higgs_design(P: fuzzy.FuzzyProduct, Om: torch.Tensor) -> torch.Tensor:
    """(4N², d, d): H(φ) for each unit doublet coordinate φ = e_ij ⊗ e_k."""
    N = P.N
    ops = []
    for i in range(N):
        for j in range(N):
            for k in range(4):
                phi = [[[0, 0, 0, 0] for _ in range(N)] for _ in range(N)]
                phi[i][j][k] = 1
                ops.append(higgs_phi(P, Om, phi))
    return torch.stack(ops)


def real_solve(B: torch.Tensor, Z: torch.Tensor):
    """Real coordinates c with Σ c_k B_k = Z (least squares over ℝ), and the relative residual."""
    X = B.reshape(len(B), -1).T
    M = torch.cat([X.real, X.imag])
    z = torch.cat([Z.reshape(-1).real, Z.reshape(-1).imag])
    c = torch.linalg.lstsq(M, z.reshape(-1, 1), driver="gelsd").solution.reshape(-1)
    res = float((M @ c - z).norm() / max(float(z.norm()), 1e-300))
    return c, res


def record_fields(P: fuzzy.FuzzyProduct, theta, nab, h, meta: dict | None = None, F: RealFrame | None = None,
                  unimodular: bool = False) -> dict:
    """Exact record from float fields: ∇_μ (physical, ∇ = ad(L) ⊗ 1 + A + JAJ⁻¹ for some real-form (L, A)) and h (a
    Hermitian element of the real Higgs carrier). unimodular=True fits with τ = 0 (the residual says whether the
    configuration was unimodular)."""
    assert P.real
    N = P.N
    F = RealFrame(P) if F is None else F
    G = gauge_design(P, F, unimodular)
    L, A_up, A_dg, tau, worst = [], [], [], [], 0.0
    for X in nab:
        c, res = real_solve(G, X)
        worst = max(worst, res)
        Lm, up, dg, t = split_coords(N, [Fraction(float(x)) for x in c], unimodular)
        L.append(Lm); A_up.append(up); A_dg.append(dg); tau.append(t)
    th = torch.as_tensor(theta, dtype=torch.float64)
    cH, resH = real_solve(higgs_design(P, omega_basis(P, th)), h)
    cH = [Fraction(float(x)) for x in cH]
    phi = [[cH[4 * (N * i + j): 4 * (N * i + j) + 4] for j in range(N)] for i in range(N)]
    m = dict(meta or {})
    m["fit_residual_gauge"], m["fit_residual_higgs"] = worst, resH
    return {"format": FORMAT, "N": N, "basis": F.as_dict(),
            "theta": [q(float(t)) for t in th],
            "L": [[q(x) for x in Lm] for Lm in L],
            "A_upper": [[[q(x) for x in c] for c in Am] for Am in A_up],
            "A_diag": [[[q(x) for x in c] for c in Am] for Am in A_dg],
            "tau": [[q(x) for x in t] for t in tau],
            "phi": [[[q(x) for x in v] for v in row] for row in phi],
            "unimodular": [all(x == 0 for x in t) for t in tau],
            "meta": m}


def record_config(C, x, y, meta: dict | None = None, unimodular: bool = False) -> dict:
    """Record a dynamics.ProductConfig point (x, y) of the real form."""
    nab, _ = C.fields(x, y)
    h = torch.einsum("k,kab->ab", y.to(CT), C.Hb)
    return record_fields(C.P, C.theta, nab, h, meta, unimodular=unimodular)


def save(path, rec: dict) -> None:
    with open(path, "w") as fh:
        json.dump(rec, fh)


def load(path) -> dict:
    with open(path) as fh:
        return json.load(fh)
