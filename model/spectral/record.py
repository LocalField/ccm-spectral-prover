"""Exact checkpoint records for the fuzzy (0,4) × F model (record-format rule, harness/README.md link 2).

Training keeps its SVD bases (dynamics.ProductConfig). At a checkpoint the fields are rewritten as exact ℚ(i)
coordinates in a fixed basis taken from carrier_basis(), and the stored tuple *defines* D_A; every reported value
refers to that tuple, not to the float D.

Stored tuple (all numbers exact rationals, written "p/q"):
    θ ∈ ℚ¹⁰,  L_μ ∈ M_N(ℚ(i)),  c ∈ ℚ(i)^{4 × N × N × |K|},  d ∈ ℚ(i)^{N × N × |K| × |K|}
with K ⊂ {0..23} the fixed ℚ(i)-basis of span π_F(A_F) (greedy, exact; |K| = 15). It defines

    L_μ = (L̃_μ − L̃_μ*) / 2                                          (anti-Hermitian: the Barrett–Glaser variable)
    Ã_μ = Σ c[μ,i,j,k] (E_ij ⊗ 1_N) ⊗ π_F[k],   A_μ = T₀((Ã_μ − Ã_μ*) / 2)   (anti-Hermitian, in fiberAlg, Tr_{H_F} A_μ = 0)
    H̃   = Σ d[i,l,a,b] (E_il ⊗ 1_N) ⊗ π_F[a] [D_F(θ), π_F[b]],   H = (H̃ + H̃*) / 2   (Hermitian, in higgsAlg)
    ∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹,   Φ = 1 ⊗ D_F(θ) + H + J H J⁻¹,   D_A = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ

where T₀ removes the M_N ⊗ 1_F component (A ↦ A − X ⊗ 1_F with X = Tr_{H_F} A / 32). This is the operator of the Lean
theorem `CCM.Fuzzy.vac_DA_gauge_covariance` (lean/CCM/Fuzzy/Gauge.lean).

Why L is kept separate and A is unimodular. For anti-Hermitian X, L(X) ⊗ 1_F + J (L(X) ⊗ 1_F) J⁻¹ = ad(X) ⊗ 1, so the
M_N ⊗ 1_F component of A is a shift of L, and Tr_{H_F} A = 0 holds exactly when that component vanishes. In the complex
model the physical space splits as {A + JAJ⁻¹ : Tr_{H_F} A = 0} ⊕ ad(su(N)) ⊗ 1, of dimensions 14N² + (N² − 1): proved
for every N (Lean `CCM.Fuzzy.format2_convention`, `format2_disjoint`; [measured] 56 + 3 at N = 2, 126 + 8 at N = 3). "Unimodular A plus a separate L" is therefore the same space as "unrestricted A with L = 0", with L
kept as the Barrett–Glaser ensemble variable. Format 1 (L = 0) is superseded. In the real form M_N(ℝ) ⊗ A_F the trace
condition is instead a genuine cut (13 → 12 at N = 1), so this convention is for the complex model only.

Certified evaluation of values from the tuple is not built yet; when it is, it evaluates the right-hand side of
`trace_four_norms` in ball arithmetic.
"""
from fractions import Fraction
import json

import torch

from . import fuzzy

CT = torch.complex128
FORMAT = "ccm-fuzzy-record/2"


# ---------------------------------------------------------------- exact helpers
def q(x) -> str:
    """A float (or int / Fraction) as an exact rational string. Floats are dyadic, so this loses nothing."""
    f = Fraction(x) if not isinstance(x, Fraction) else x
    return f"{f.numerator}/{f.denominator}"


def unq(s: str) -> Fraction:
    return Fraction(s)


def qc(z) -> list:
    z = complex(z)
    return [q(z.real), q(z.imag)]


def fixed_K(P: fuzzy.FuzzyProduct) -> tuple:
    """Greedy ℚ(i)-basis of span_ℂ π_F(A_F) among the 24 generators, by exact elimination (entries are in ℤ[i])."""
    vecs = [[(Fraction(int(round(float(z.real)))), Fraction(int(round(float(z.imag))))) for z in g.reshape(-1).tolist()]
            for g in P.piF]
    for g, v in zip(P.piF, vecs):                       # the generators really are Gaussian-integer matrices
        assert all(complex(*map(float, e)) == complex(z) for e, z in zip(v, g.reshape(-1).tolist()))
    mul = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    inv = lambda a: (a[0] / (a[0] ** 2 + a[1] ** 2), -a[1] / (a[0] ** 2 + a[1] ** 2))
    rows, K = [], []                                   # rows: (pivot index, reduced vector with pivot entry 1)
    for k, v in enumerate(vecs):
        v = list(v)
        for p, r in rows:
            c = v[p]
            if c != (0, 0):
                v = [(a[0] - (m := mul(c, b))[0], a[1] - m[1]) for a, b in zip(v, r)]
        piv = next((i for i, a in enumerate(v) if a != (0, 0)), None)
        if piv is None:
            continue
        s = inv(v[piv])
        rows.append((piv, [mul(s, a) for a in v]))
        K.append(k)
    return tuple(K)


# ---------------------------------------------------------------- float field → exact coordinates
def gauge_preimage(P: fuzzy.FuzzyProduct, X: torch.Tensor, K: tuple):
    """A anti-Hermitian in the carrier with A + JAJ⁻¹ = X and Tr_H A = 0 (the slice that fixes the J-redundant
    i·1 direction). Uses the block form X[(a,b),(c,d)] = δ_bd A_ac + δ_ac J_F(A_bd). Returns (A_blocks, residual)."""
    N = P.N
    X4 = X.reshape(N, N, 32, N, N, 32)
    jF = lambda Z: P.UF @ Z.conj() @ P.UF.conj().T
    Pk = P.piF[list(K)]
    blocks = [[None] * N for _ in range(N)]
    for a in range(N):
        for c in range(N):
            if a != c:
                blocks[a][c] = sum(X4[a, b, :, c, b, :] for b in range(N)) / N
    # diagonal blocks: Y_ab = A_aa + J_F(A_bb), A_aa anti-Hermitian in span Pk; real basis of that space
    cand = torch.cat([0.5 * (Pk - Pk.conj().transpose(1, 2)), 0.5 * (1j * Pk - (1j * Pk).conj().transpose(1, 2))])
    M = torch.cat([cand.reshape(len(cand), -1).real, cand.reshape(len(cand), -1).imag], 1)
    _, s, Vh = torch.linalg.svd(M, full_matrices=False)
    r = int((s > 1e-10 * s[0]).sum())
    V = torch.complex(Vh[:r, :1024], Vh[:r, 1024:]).reshape(r, 32, 32)
    JV = torch.stack([jF(v) for v in V])
    rows, rhs = [], []
    for a in range(N):
        for b in range(N):
            blk = torch.zeros(r * N, 1024, dtype=CT)
            blk[a * r:(a + 1) * r] += V.reshape(r, -1)
            blk[b * r:(b + 1) * r] += JV.reshape(r, -1)
            rows.append(torch.cat([blk.real, blk.imag], 1))
            y = X4[a, b, :, a, b, :].reshape(-1)
            rhs.append(torch.cat([y.real, y.imag]))
    tr = torch.cat([torch.diagonal(v).sum().imag.reshape(1) for v in V]).repeat(N)   # Σ_a Tr A_aa = 0
    Amat = torch.cat([torch.cat(rows, 1), tr.reshape(-1, 1)], 1).T
    bvec = torch.cat([torch.cat(rhs), torch.zeros(1, dtype=torch.float64)])
    sol = torch.linalg.lstsq(Amat, bvec.reshape(-1, 1), driver="gelsd").solution.reshape(N, r)
    for a in range(N):
        blocks[a][a] = torch.einsum("q,qab->ab", sol[a].to(CT), V)
    A = assemble(N, blocks)
    res = float((A + P.J_conj(A, P.U_MF) - X).norm() / max(float(X.norm()), 1e-300))
    return blocks, res


def assemble(N: int, blocks) -> torch.Tensor:
    """Σ_ij (E_ij ⊗ 1_N) ⊗ blocks[i][j] on M_N ⊗ H_F."""
    out = torch.zeros(N * N * 32, N * N * 32, dtype=CT)
    for i in range(N):
        for j in range(N):
            E = torch.zeros(N, N, dtype=CT)
            E[i, j] = 1
            out += torch.kron(torch.kron(E, torch.eye(N, dtype=CT)), blocks[i][j])
    return out


def coords(span: torch.Tensor, Z: torch.Tensor) -> torch.Tensor:
    """Least-squares (min-norm) complex coordinates of Z in the span of `span` (gelsd: see fuzzy.in_span)."""
    B = span.reshape(len(span), -1).T
    return torch.linalg.lstsq(B, Z.reshape(-1, 1), driver="gelsd").solution.reshape(-1)


def higgs_generators(P: fuzzy.FuzzyProduct, theta, K: tuple) -> torch.Tensor:
    DF = P.D_F(theta)
    Pk = P.piF[list(K)]
    return torch.stack([Pk[a] @ (DF @ Pk[b] - Pk[b] @ DF) for a in range(len(K)) for b in range(len(K))])


def split_trace(N: int, A: torch.Tensor):
    """A = X ⊗ 1_F + A₀ with Tr_{H_F} A₀ = 0. Returns (X, A₀), with X ∈ M_N anti-Hermitian when A is."""
    A4 = A.reshape(N, N, 32, N, N, 32)
    X = torch.stack([torch.stack([sum(torch.diagonal(A4[i, b, :, j, b, :]).sum() for b in range(N)) / (32 * N)
                                  for j in range(N)]) for i in range(N)])
    return X, A - torch.kron(torch.kron(X, torch.eye(N, dtype=CT)), torch.eye(32, dtype=CT))


def normalise(P: fuzzy.FuzzyProduct, Ls, A):
    """Move the M_N ⊗ 1_F part of each A_μ into L_μ (ad(X) ⊗ 1 = L(X) ⊗ 1 + J(L(X) ⊗ 1)J⁻¹), then drop the trace of L
    (ad(c·1) = 0). ∇_μ is unchanged."""
    N = P.N
    outL, outA = [], []
    for Lm, Am in zip(Ls, A):
        X, A0 = split_trace(N, Am)
        Ln = Lm + X
        outL.append(Ln - (torch.diagonal(Ln).sum() / N) * torch.eye(N, dtype=CT))
        outA.append(A0)
    return outL, outA


def record_fields(P: fuzzy.FuzzyProduct, theta, Ls, A, h, K: tuple | None = None, meta: dict | None = None) -> dict:
    """Exact record from float fields: L_μ (anti-Hermitian N×N), A_μ (anti-Hermitian carrier elements) and h (a
    Hermitian Higgs-carrier element). The M_N ⊗ 1_F part of A_μ is moved into L_μ first (`normalise`)."""
    Ls, A = normalise(P, Ls, A)
    N = P.N
    K = fixed_K(P) if K is None else K
    Pk = P.piF[list(K)]
    om = higgs_generators(P, theta, K)
    c, d = [], []
    for mu in range(4):
        A4 = A[mu].reshape(N, N, 32, N, N, 32)
        c.append([[[qc(z) for z in coords(Pk, sum(A4[i, b, :, j, b, :] for b in range(N)) / N).tolist()]
                   for j in range(N)] for i in range(N)])
    h4 = h.reshape(N, N, 32, N, N, 32)
    d = [[[qc(z) for z in coords(om, sum(h4[i, b, :, l, b, :] for b in range(N)) / N).tolist()]
          for l in range(N)] for i in range(N)]
    return {"format": FORMAT, "N": N, "K": list(K),
            "theta": [q(float(t)) for t in theta],
            "L": [[[qc(z) for z in row] for row in Lm.tolist()] for Lm in Ls],
            "A": c, "H": d, "meta": meta or {}}


def record_config(C, x, y, meta: dict | None = None) -> dict:
    """Record a dynamics.ProductConfig point (x, y). ∇_μ there is a physical field X_μ with no separate L. The record
    takes a preimage A of X_μ, and `normalise` then splits it into the Barrett–Glaser L_μ ∈ su(N) and a unimodular A_μ."""
    P = C.P
    K = fixed_K(P)
    nab, _ = C.fields(x, y)
    A, worst = [], 0.0
    for X in nab:
        blocks, res = gauge_preimage(P, X, K)
        A.append(assemble(P.N, blocks))
        worst = max(worst, res)
    h = torch.einsum("k,kab->ab", y.to(CT), C.Hb)
    Ls = [torch.zeros(P.N, P.N, dtype=CT)] * 4
    m = dict(meta or {})
    m["preimage_residual"] = worst
    return record_fields(P, C.theta, Ls, A, h, K, m)


# ---------------------------------------------------------------- the tuple → D_A (float evaluation; not certified)
def fields_from_record(P: fuzzy.FuzzyProduct, rec: dict):
    """(∇_μ, Φ) as defined by the stored tuple, evaluated in float64."""
    assert rec["format"] == FORMAT and rec["N"] == P.N
    N, K = P.N, tuple(rec["K"])
    cf = lambda z: complex(float(unq(z[0])), float(unq(z[1])))
    theta = torch.tensor([float(unq(t)) for t in rec["theta"]], dtype=torch.float64)
    Pk = P.piF[list(K)]
    om = higgs_generators(P, theta, K)
    nab = []
    for mu in range(4):
        blocks = [[torch.einsum("k,kab->ab", torch.tensor([cf(z) for z in rec["A"][mu][i][j]], dtype=CT), Pk)
                   for j in range(N)] for i in range(N)]
        At = assemble(N, blocks)
        A = split_trace(N, 0.5 * (At - At.conj().T))[1]
        Lt = torch.tensor([[cf(z) for z in row] for row in rec["L"][mu]], dtype=CT)
        Lm = 0.5 * (Lt - Lt.conj().T)
        nab.append(torch.kron(P.ad(Lm), P.IF) + A + P.J_conj(A, P.U_MF))
    blocks = [[torch.einsum("k,kab->ab", torch.tensor([cf(z) for z in rec["H"][i][l]], dtype=CT), om)
               for l in range(N)] for i in range(N)]
    Ht = assemble(N, blocks)
    H = 0.5 * (Ht + Ht.conj().T)
    Phi = torch.kron(P.IM, P.D_F(theta)) + H + P.J_conj(H, P.U_MF)
    return nab, Phi


def save(path, rec: dict) -> None:
    with open(path, "w") as fh:
        json.dump(rec, fh)


def load(path) -> dict:
    with open(path) as fh:
        return json.load(fh)
