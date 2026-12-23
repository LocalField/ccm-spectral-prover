"""Identification on the product fuzzy (0,4) × F. Is the gauge+Higgs configuration recoverable from its thermal
state through the triple's own observables (an algebra plus one-forms of a fixed D₀)?

    unknown   q = (x, y) ∈ ℝ²⁶⁸ at N = 2 (physical coordinates, `dynamics.py`); θ fixed at teacher 101 (given to the student)
    teachers  final configurations of HMC chains (g = −2, seeds 101–103); data τ = gibbs(H*, β), β := 4/λ_max(H*)
    window    real-orthonormal basis of span(π(M_N ⊗ alg) ∪ {a[D₀, b]}), D₀ = an independent chain (seed 900);
              primary alg = A_PS (W_PS^×), secondary alg = A_F (W₁^×, probe only)
    loss      mean_{a,b∈W} |Tr τab − Tr τ b σ_q(a)|², σ_q = Ad e^{−βH_q}   (the ℓ² surrogate of identify.py)
    protocol  continuation along τ_s = τ^s / Tr τ^s; complex64 training on the GPU, complex128 scoring

Grading blocks. D_A is odd for γ = γ_B ⊗ 1 ⊗ Γm, which is diagonal with 256 entries of each sign. In the γ-ordered basis
D = [[0, X], [Xᴴ, 0]] with X (256×256) affine in q, and H = D² = diag(XXᴴ, XᴴX). The algebra is even (diagonal blocks)
and the one-forms are odd (off-diagonal blocks), so the defect matrix has no even–odd entries.

Runs (the labels in the function names and output):
    G3    the protocol above, from cold starts
    G3b   the same with the gauge+base block of the start set to exactly 0
    G3-F  plain factorisation against the teacher's H*, from an isotypic initialiser (no KMS data)
    G3-S  a convex step (Gibbs variational principle) that recovers H up to a constant from two-point data on the
          bimodule window, then the G3-F factorisation of the result
P1, P2, … and C1, C2, … in the output are the criteria and checks of each run, fixed before it was started.

Run:  cd model && ../.venv/bin/python -m spectral.product_identify [checks|train|report]
"""
import hashlib
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
import torch
from torch.utils.checkpoint import checkpoint

from . import admissible, dynamics, fuzzy, identify, triple
from .fuzzy import CT

N = 2
G_TEACHER = -2.0
TEACHER_SEEDS = (101, 102, 103)
D0_SEED, D0_GENERIC = 900, 901
INITS = (0, 1, 2)
H_LEVELS = (1e-4, 1e-3)
RUNS = Path(__file__).resolve().parents[1] / "runs" / "g3"
R64 = torch.float64


# ---------------------------------------------------------------------------------------------------- the product
class Product:
    """The N = 2 product at θ = teacher 101, in γ-ordered blocks, with X(q) = X₀ + Σ q_k B_k."""

    def __init__(self):
        self.P = fuzzy.FuzzyProduct(N)
        self.theta = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
        self.C = dynamics.ProductConfig(self.P, self.theta, physical=True)
        d = torch.diag(self.P.G).real
        self.plus, self.minus = torch.nonzero(d > 0).flatten(), torch.nonzero(d < 0).flatten()
        self.half = len(self.plus)
        self.nX, self.nH = self.C.dims
        self.dim = self.nX + self.nH
        self.X0 = self.block_X(self.dirac(torch.zeros(self.dim, dtype=R64)))
        self.B = torch.stack([self.block_X(self.dirac(e)) for e in torch.eye(self.dim, dtype=R64)]) - self.X0

    def split(self, q):
        return q[:self.nX].reshape(4, -1), q[self.nX:]

    def dirac(self, q):
        return self.P.dirac_fluct(*self.C.fields(*self.split(q)))

    def block_X(self, D):
        """The (+,−) block of an odd operator; asserts oddness."""
        Dp = D[self.plus][:, self.plus]
        assert float(Dp.abs().max()) < 1e-10 * max(1.0, float(D.abs().max())), "D is not odd for the grading"
        return D[self.plus][:, self.minus]

    def blocks(self, A):
        """γ-blocks (++, −−, +−, −+) of a full operator."""
        p, m = self.plus, self.minus
        return A[p][:, p], A[m][:, m], A[p][:, m], A[m][:, p]

    def X(self, q, B=None, X0=None):
        B = self.B if B is None else B
        X0 = self.X0 if X0 is None else X0
        return X0 + torch.einsum("k,kij->ij", q.to(B.dtype), B)


def H_blocks(X):
    return X @ X.mH, X.mH @ X


# ---------------------------------------------------------------------------------------------------- teachers
def configs(prod: Product, recompute=False) -> dict:
    """Final configurations of HMC chains at g = −2 (CPU float64, disordered start, 300 + 100 trajectories)."""
    f = RUNS / "configs.npz"
    if f.exists() and not recompute:
        z = np.load(f)
        return {int(k[1:]): z[k] for k in z.files}
    RUNS.mkdir(parents=True, exist_ok=True)
    out = {}
    for s in TEACHER_SEEDS + (D0_SEED, D0_GENERIC):
        t = time.time()
        r = dynamics.hmc(prod.C, G_TEACHER, n_therm=300, n_meas=100, seed=s, spectrum_every=0)
        out[s] = r["q_final"]
        print(f"HMC chain {s}: acc {r['acc'].mean():.2f}  ‖q‖ {np.linalg.norm(out[s]):.3f}  ({time.time() - t:.0f} s)", flush=True)
    np.savez(f, **{f"s{k}": v for k, v in out.items()})
    return out


def teacher_data(prod: Product, q_star):
    """X*, H* blocks, β = 4/λ_max(H*), τ blocks and their exact logs (from the data's own eigendecomposition)."""
    q = torch.as_tensor(q_star, dtype=R64)
    X = prod.X(q)
    Hp, Hm = H_blocks(X)
    lam_max = float(max(torch.linalg.eigvalsh(Hp)[-1], torch.linalg.eigvalsh(Hm)[-1]))
    beta = 4.0 / lam_max
    tau, logtau = gibbs_blocks((Hp, Hm), beta)
    return {"q": q, "X": X, "H": (Hp, Hm), "beta": beta, "tau": tau, "logtau": logtau, "lam_max": lam_max}


def gibbs_blocks(Hb, beta):
    ws = [torch.linalg.eigh(H) for H in Hb]
    c = min(float(w[0][0]) for w in ws)
    logZ = math.log(sum(float(torch.exp(-beta * (w[0] - c)).sum()) for w in ws)) - beta * c
    tau = tuple((V * torch.exp(-beta * w - logZ)) @ V.mH for w, V in ws)
    logtau = tuple(-beta * H - logZ * torch.eye(len(H), dtype=H.dtype) for H in Hb)
    return tau, logtau


def data_path(tau, eta=0.1, stages=20):
    """τ_s = τ^s / Tr τ^s from the data's own log: [(s, τ_s blocks), …], s = 1 − (1−η)^t, then s = 1."""
    eig = [torch.linalg.eigh(t) for t in tau]
    out = []
    for t in list(range(1, stages + 1)) + [None]:
        s = 1.0 if t is None else 1.0 - (1.0 - eta) ** t
        logs = [s * torch.log(w.clamp_min(1e-300)) for w, _ in eig]
        m = max(float(l.max()) for l in logs)
        Z = sum(float(torch.exp(l - m).sum()) for l in logs)
        out.append((s, tuple((V * torch.exp(l - m)) @ V.mH / Z for (_, V), l in zip(eig, logs))))
    return out


# ---------------------------------------------------------------------------------------------------- windows
def algebra_ops(prod: Product, alg: str):
    """Real-orthonormal basis of π(M_N ⊗ alg) on M ⊗ F (128×128). alg ∈ {"F", "PS"}."""
    P = prod.P
    pi = P.piF if alg == "F" else torch.as_tensor(fuzzy.to_complex_linear(admissible.pati_salam_action().astype(float)), dtype=CT)
    out = []
    for i in range(N):
        for j in range(N):
            for u in (1, 1j):
                m = torch.zeros(N, N, dtype=CT)
                m[i, j] = u
                out += [torch.kron(P.L(m), p) for p in pi]
    return dynamics.real_span_basis(torch.stack(out))


def _realvec(Z):
    Z = Z.reshape(len(Z), -1)
    return torch.cat([Z.real, Z.imag], 1)


def oneform_basis(alg, comps, tol=1e-9):
    """COMPLETE real-orthonormal basis of span{a[D₀, b] : a, b ∈ alg}, in the Clifford-component representation
    (B_μ, B_Φ) with a[D₀, b] = Σ γ^μ ⊗ a[∇₀_μ, b] + γ_B ⊗ a[Φ₀, b]. Every (a, b) pair is processed, one b at a time,
    with two Gram–Schmidt passes against the running basis."""
    n = len(alg)
    Q = torch.zeros(0, 2 * len(comps) * alg.shape[-1] ** 2, dtype=R64)
    scale = 0.0
    for j in range(n):
        b = alg[j]
        G = torch.stack([alg @ (Dc @ b - b @ Dc) for Dc in comps], 1)              # (n, 5, 128, 128)
        R = _realvec(G)
        nrm = R.norm(dim=1)
        scale = max(scale, float(nrm.max()))
        for _ in range(2):
            R = R - (R @ Q.T) @ Q
        keep = R.norm(dim=1) > tol * scale
        if keep.any():
            _, s, Vh = torch.linalg.svd(R[keep], full_matrices=False)
            new = Vh[s > tol * scale]
            new = new - (new @ Q.T) @ Q
            new = new / new.norm(dim=1, keepdim=True)
            Q = torch.cat([Q, new])
    m = Q.shape[1] // 2
    return (Q[:, :m] + 1j * Q[:, m:]).reshape(len(Q), len(comps), *alg.shape[-2:]).to(CT)


def window_blocks(prod: Product, A, O):
    """γ-blocks of the full-space window: algebra elements 1_V ⊗ a (even) and one-forms Σ_c Γ_c ⊗ o_c (odd), each
    divided by 2 = ‖1_V‖ so that a real-orthonormal basis on M ⊗ F stays orthonormal on the full space."""
    P = prod.P
    gam = list(P.gamma) + [P.gamma_B]
    WE, WO = [], []
    for a in A:
        pp, mm, pm, mp = prod.blocks(torch.kron(P.IV, a) / 2)
        assert float(max(pm.abs().max(), mp.abs().max())) < 1e-12, "algebra element not even"
        WE.append(torch.stack([pp, mm]))
    for o in O:
        pp, mm, pm, mp = prod.blocks(sum(torch.kron(g, o[c]) for c, g in enumerate(gam)) / 2)
        assert float(max(pp.abs().max(), mm.abs().max())) < 1e-12, "one-form not odd"
        WO.append(torch.stack([pm, mp]))
    return {"WE": torch.stack(WE), "WO": torch.stack(WO)}


def build_window(prod: Product, alg: str, q0, cache=True):
    """Window blocks: even (n_E, 2, 256, 256) = (++, −−) from the algebra; odd (n_O, 2, 256, 256) = (+−, −+) from
    the one-forms of D₀ = D(q0). Frobenius-orthonormal over ℝ in the full space."""
    f = RUNS / f"window_{alg}_{hashlib.sha1(np.asarray(q0, dtype=np.float64).tobytes()).hexdigest()[:10]}.pt"
    if cache and f.exists():
        return torch.load(f)
    A = algebra_ops(prod, alg)
    nab, Phi = prod.C.fields(*prod.split(torch.as_tensor(q0, dtype=R64)))
    W = window_blocks(prod, A, oneform_basis(A, list(nab) + [Phi]))
    W["alg"] = alg
    if cache:
        RUNS.mkdir(parents=True, exist_ok=True)
        torch.save(W, f)
    return W


def on_device(W, device, dtype):
    WE, WO = W["WE"].to(device, dtype), W["WO"].to(device, dtype)
    return {"WE": WE, "WO": WO,
            "PE": WE.transpose(-1, -2).reshape(len(WE), -1).contiguous(),
            "PO": torch.stack([WO[:, 1].transpose(-1, -2), WO[:, 0].transpose(-1, -2)], 1).reshape(len(WO), -1).contiguous(),
            "n": len(WE) + len(WO)}


# ---------------------------------------------------------------------------------------------------- the defect
def _exp_pair(Hb, beta):
    """(E, E⁻¹) per block with a common scalar shift (σ = Ad E is shift-invariant)."""
    c = sum(torch.diagonal(H).real.sum() for H in Hb) / sum(len(H) for H in Hb)
    I = torch.eye(len(Hb[0]), dtype=Hb[0].dtype, device=Hb[0].device)
    return [torch.linalg.matrix_exp(-beta * (H - c * I)) for H in Hb], [torch.linalg.matrix_exp(beta * (H - c * I)) for H in Hb]


def _even_K(A, tau, E, Ei):
    return torch.stack([tau[k] @ A[:, k] - E[k] @ A[:, k] @ (Ei[k] @ tau[k]) for k in range(2)], 1)


def _odd_K(A, tau, E, Ei):
    return torch.stack([tau[0] @ A[:, 0] - E[0] @ A[:, 0] @ (Ei[1] @ tau[1]),
                        tau[1] @ A[:, 1] - E[1] @ A[:, 1] @ (Ei[0] @ tau[0])], 1)


def _sq_even(A, PE, tau0, tau1, E0, E1, Ei0, Ei1):
    M = _even_K(A, (tau0, tau1), (E0, E1), (Ei0, Ei1)).reshape(len(A), -1) @ PE.T
    return (M.real ** 2 + M.imag ** 2).sum()


def _sq_odd(A, PO, tau0, tau1, E0, E1, Ei0, Ei1):
    M = _odd_K(A, (tau0, tau1), (E0, E1), (Ei0, Ei1)).reshape(len(A), -1) @ PO.T
    return (M.real ** 2 + M.imag ** 2).sum()


def kms_loss(X, tau, beta, Wd, chunk=128):
    """mean_{a,b∈W} |Tr τab − Tr τ b σ(a)|² (differentiable; checkpointed per chunk)."""
    E, Ei = _exp_pair(H_blocks(X), beta)
    args = (*tau, *E, *Ei)
    tot = checkpoint(_sq_even, Wd["WE"], Wd["PE"], *args, use_reentrant=False)
    for c in range(0, len(Wd["WO"]), chunk):
        tot = tot + checkpoint(_sq_odd, Wd["WO"][c:c + chunk], Wd["PO"], *args, use_reentrant=False)
    return tot / Wd["n"] ** 2


@torch.no_grad()
def kms_eval(Hb, tau, beta, Wd, chunk=64):
    """(ℓ² loss, ε = max |M_ab|) for given H blocks (Hb = None means H = 0, i.e. the trace test)."""
    if Hb is None:
        I = torch.eye(len(tau[0]), dtype=tau[0].dtype, device=tau[0].device)
        E = Ei = [I, I]
    else:
        E, Ei = _exp_pair(Hb, beta)
    tot, eps = 0.0, 0.0
    for name, Kf, P in (("WE", _even_K, Wd["PE"]), ("WO", _odd_K, Wd["PO"])):
        for c in range(0, len(Wd[name]), chunk):
            A = Wd[name][c:c + chunk]
            M = Kf(A, tau, E, Ei).reshape(len(A), -1) @ P.T
            tot += float((M.abs() ** 2).sum())
            eps = max(eps, float(M.abs().max()))
    return tot / Wd["n"] ** 2, eps


# ---------------------------------------------------------------------------------------------------- linearisation
def frechet_exp(H, dH, beta):
    """δE: derivative of e^{−β(H − c)} along dH (block-matrix exponential), with the same shift c as _exp_pair."""
    n = len(H)
    Z = torch.zeros(2 * n, 2 * n, dtype=H.dtype, device=H.device)
    Z[:n, :n] = Z[n:, n:] = -beta * H
    Z[:n, n:] = -beta * dH
    return torch.linalg.matrix_exp(Z)[:n, n:]


def sketch_elements(W, n_each, seed, device, dtype):
    """n_each random even and odd elements of span W (real Gaussian coefficients), for a and for b."""
    g = torch.Generator().manual_seed(seed)
    out = {}
    for key, name in (("aE", "WE"), ("bE", "WE"), ("aO", "WO"), ("bO", "WO")):
        c = torch.randn(n_each, len(W[name]), generator=g, dtype=R64)
        out[key] = torch.einsum("rk,kxij->rxij", c.to(W[name].dtype), W[name]).to(device, dtype)
    return out


def sketch_defect(Hb, tau, beta, S):
    """M_ab on the sketch rows (forward, exact): [even×even; odd×odd] flattened (complex)."""
    E, Ei = _exp_pair(Hb, beta)
    rows = []
    for a, b, Kf, sw in ((S["aE"], S["bE"], _even_K, False), (S["aO"], S["bO"], _odd_K, True)):
        K = Kf(a, tau, E, Ei)
        Pb = (torch.stack([b[:, 1], b[:, 0]], 1) if sw else b).transpose(-1, -2).reshape(len(b), -1)
        rows.append((K.reshape(len(a), -1) @ Pb.T).reshape(-1))
    return torch.cat(rows)


def sketch_jacobian(prod: Product, T, S, device="cuda", dirs=None):
    """Exact linearisation of the sketch rows at the teacher: δM_ab = −Tr(τ b δσ(a)),
    δσ(a) = δE a E⁻¹ − σ(a) δE E⁻¹ (block-wise). Returns a complex (rows, dim) matrix."""
    dt = torch.complex128
    X = T["X"].to(device, dt)
    Hp, Hm = H_blocks(X)
    beta = T["beta"]
    tau = [t.to(device, dt) for t in T["tau"]]
    E, Ei = _exp_pair((Hp, Hm), beta)
    c = float((torch.diagonal(Hp).real.sum() + torch.diagonal(Hm).real.sum()) / (2 * len(Hp)))
    I = torch.eye(len(Hp), dtype=dt, device=device)
    Hs = (Hp - c * I, Hm - c * I)
    sig = {"E": [E[k] @ S["aE"][:, k] @ Ei[k] for k in range(2)],
           "O": [E[0] @ S["aO"][:, 0] @ Ei[1], E[1] @ S["aO"][:, 1] @ Ei[0]]}
    tbE = [tau[k] @ S["bE"][:, k] for k in range(2)]                         # (τ b)_kk
    tbO = [tau[0] @ S["bO"][:, 0], tau[1] @ S["bO"][:, 1]]                  # (τ b)_{+−}, (τ b)_{−+}
    B = prod.B.to(device, dt)
    cols = []
    for k in (range(len(B)) if dirs is None else dirs):
        dHp, dHm = B[k] @ X.mH + X @ B[k].mH, B[k].mH @ X + X.mH @ B[k]
        dE = (frechet_exp(Hs[0], dHp, beta), frechet_exp(Hs[1], dHm, beta))
        G = (dE[0] @ Ei[0], dE[1] @ Ei[1])
        # even: δσ(a)_j = δE_j a_j E⁻¹_j − σ(a)_j G_j ;  Tr(τ b δσ(a)) = Σ_j Tr((τb)_j δσ_j)
        dsE = [dE[j] @ S["aE"][:, j] @ Ei[j] - sig["E"][j] @ G[j] for j in range(2)]
        mE = -sum(torch.einsum("bxy,ayx->ab", tbE[j], dsE[j]) for j in range(2))
        # odd: δσ_{+−} = δE₊ a_{+−} E₋⁻¹ − σ_{+−} G₋ ; δσ_{−+} = δE₋ a_{−+} E₊⁻¹ − σ_{−+} G₊
        dpm = dE[0] @ S["aO"][:, 0] @ Ei[1] - sig["O"][0] @ G[1]
        dmp = dE[1] @ S["aO"][:, 1] @ Ei[0] - sig["O"][1] @ G[0]
        # Tr(τ b δσ) = Tr((τb)_{+−} δσ_{−+}) + Tr((τb)_{−+} δσ_{+−})
        mO = -(torch.einsum("bxy,ayx->ab", tbO[0], dmp) + torch.einsum("bxy,ayx->ab", tbO[1], dpm))
        cols.append(torch.cat([mE.reshape(-1), mO.reshape(-1)]).cpu())
    return torch.stack(cols, 1)


def real_rank(J, rel_tol=1e-8):
    """Rank over ℝ of a complex (rows, dim) matrix acting on real coordinates, with the singular values."""
    Jr = torch.cat([J.real, J.imag]) if J.is_complex() else J
    s = torch.linalg.svdvals(Jr)
    r = int((s > rel_tol * s[0]).sum())
    gap = float(s[r - 1] / s[r]) if 0 < r < len(s) and s[r] > 0 else float("inf")
    return r, s, gap


def jacobian_H(prod: Product, T):
    """Exact ∂H/∂q at the teacher (real-stacked columns)."""
    X, B = T["X"], prod.B
    cols = []
    for k in range(len(B)):
        dHp, dHm = B[k] @ X.mH + X @ B[k].mH, B[k].mH @ X + X.mH @ B[k]
        v = torch.cat([dHp.reshape(-1), dHm.reshape(-1)])
        cols.append(torch.cat([v.real, v.imag]))
    return torch.stack(cols, 1)


def gauge_tangent(prod: Product, q):
    """Coordinates of [ξ, D(q)] for ξ = X + JXJ⁻¹ over a real basis of anti-Hermitian X ∈ L(M_N) ⊗ π_F(A_F), with the
    projection residuals (the configuration tangent must contain them)."""
    P, Cf = prod.P, prod.C
    carrier = P.carrier_basis()
    Xa = dynamics.real_span_basis(torch.stack([0.5 * (x - x.conj().T) for x in carrier]))
    nab, Phi = Cf.fields(*prod.split(q))
    K = torch.stack([h + P.J_conj(h, P.U_MF) for h in Cf.Hb])                    # y ↦ h + JhJ⁻¹
    Kr = _realvec(K).T
    vecs, res = [], []
    for X in Xa:
        xi = X + P.J_conj(X, P.U_MF)
        if float(xi.abs().max()) < 1e-10:
            continue
        dnab = [xi @ n - n @ xi for n in nab]
        dPhi = xi @ Phi - Phi @ xi
        cx = torch.stack([torch.einsum("kij,ij->k", Cf.Xb.conj(), dn).real for dn in dnab])   # Xb orthonormal over ℝ
        recon = [torch.einsum("k,kij->ij", cx[m].to(CT), Cf.Xb) for m in range(4)]
        dr = _realvec(dPhi[None])[0]
        cy = torch.linalg.lstsq(Kr, dr[:, None], driver="gelsd").solution[:, 0]
        # joint relative residual over all five components (a per-component ratio is roundoff/roundoff when ξ
        # nearly commutes with one component)
        num = sum(float((recon[m] - dnab[m]).norm()) ** 2 for m in range(4)) + float((Kr @ cy - dr).norm()) ** 2
        den = sum(float(d.norm()) ** 2 for d in dnab) + float(dr.norm()) ** 2
        vecs.append(torch.cat([cx.reshape(-1), cy]))
        res.append(math.sqrt(num / den) if den > 0 else 0.0)
    return torch.stack(vecs), max(res)


# ---------------------------------------------------------------------------------------------------- matrix EEB (complex)
def _psd_fn(M, f):
    w, V = np.linalg.eigh(0.5 * (M + M.conj().T))
    return (V * f(w)) @ V.conj().T


def d_op(A, B):
    """D_op(A‖B) = A^½ log(A^½ B⁻¹ A^½) A^½ (certificate.py, with ᵀ → *)."""
    Ah = _psd_fn(A, np.sqrt)
    return Ah @ _psd_fn(Ah @ _psd_fn(B, lambda w: 1 / w) @ Ah, np.log) @ Ah


@torch.no_grad()
def complex_onb(W, tol=1e-10):
    """Orthonormal basis over ℂ of the COMPLEX span of one parity group. The window basis is orthonormal over ℝ, and
    its span is closed under i (e.g. M_N(ℂ) ⊗ A_PS: real dim 192, complex dim 96), so the complex Gram matrix
    ω(a_k* a_l) of the real basis is singular. The matrix EEB quantifies over complex combinations x = Σ c_k a_k,
    so A, B, C are built on this basis (the correct port of ᵀ → *; on F the window was real and the two agree)."""
    Wf = W.reshape(len(W), -1)
    G = Wf.conj() @ Wf.T                                                      # G_kl = ⟨w_k, w_l⟩
    w, V = torch.linalg.eigh(0.5 * (G + G.mH))
    keep = w > tol * w.max()
    return ((V[:, keep] / w[keep].sqrt()).T @ Wf).reshape(-1, *W.shape[1:])


@torch.no_grad()
def eeb_matrices(tau, Wd, Hb=None, beta=None):
    """A_kl = ω(a_k* a_l), B_kl = ω(a_l a_k*), and (if Hb) C_kl = β ω(a_k* [H, a_l]) — block-diagonal by parity.
    With ω = Tr τ·: Tr(τ x* y) = ⟨x, yτ⟩ and Tr(τ y x*) = ⟨x, τy⟩ (Frobenius ⟨x, z⟩ = Tr x*z)."""
    out = {"A": [], "B": [], "C": []}
    for name in ("WE", "WO"):
        if "c" + name not in Wd:
            Wd["c" + name] = complex_onb(Wd[name])
        W = Wd["c" + name]
        if name == "WE":
            yt = torch.stack([W[:, k] @ tau[k] for k in range(2)], 1)            # (yτ) on (++, −−)
            ty = torch.stack([tau[k] @ W[:, k] for k in range(2)], 1)
        else:   # y = [[0, y₊₋], [y₋₊, 0]]: (yτ)₊₋ = y₊₋ τ₋, (yτ)₋₊ = y₋₊ τ₊ ; (τy)₊₋ = τ₊ y₊₋, (τy)₋₊ = τ₋ y₋₊
            yt = torch.stack([W[:, 0] @ tau[1], W[:, 1] @ tau[0]], 1)
            ty = torch.stack([tau[0] @ W[:, 0], tau[1] @ W[:, 1]], 1)
        Wf = W.reshape(len(W), -1).conj()
        out["A"].append((Wf @ yt.reshape(len(W), -1).T).cpu().numpy())
        out["B"].append((Wf @ ty.reshape(len(W), -1).T).cpu().numpy())
        if Hb is not None:
            if name == "WE":
                comm = torch.stack([Hb[k] @ W[:, k] - W[:, k] @ Hb[k] for k in range(2)], 1)
                ct = torch.stack([comm[:, k] @ tau[k] for k in range(2)], 1)
            else:
                comm = torch.stack([Hb[0] @ W[:, 0] - W[:, 0] @ Hb[1], Hb[1] @ W[:, 1] - W[:, 1] @ Hb[0]], 1)
                ct = torch.stack([comm[:, 0] @ tau[1], comm[:, 1] @ tau[0]], 1)
            C = beta * (Wf @ ct.reshape(len(W), -1).T).cpu().numpy()
            out["C"].append(0.5 * (C + C.conj().T))
    return out


def eeb_check(tau, Wd, Hb, beta, Dops=None):
    """(min eig(βC(H) − D_op)/‖D_op‖ over both parity blocks, stationarity max_a |Tr H[a, τ]| / ‖H‖)."""
    m = eeb_matrices(tau, Wd, Hb, beta)
    Dops = Dops or [d_op(A, B) for A, B in zip(m["A"], m["B"])]
    me = min(float(np.linalg.eigvalsh(C - D).min() / np.linalg.norm(D)) for C, D in zip(m["C"], Dops))
    Z = [tau[k] @ Hb[k] - Hb[k] @ tau[k] for k in range(2)]                    # [τ, H] (block-diagonal)
    stat = float(max(torch.einsum("aij,ji->a", Wd["WE"][:, k], Z[k]).abs().max() for k in range(2)))
    Hn = math.sqrt(sum(float(H.norm()) ** 2 for H in Hb))
    return me, stat / Hn, Dops


# ---------------------------------------------------------------------------------------------------- scoring
@torch.no_grad()
def score(prod: Product, T, q, Wd128, Dops=None, t_eeb=None):
    """Complex128 endpoint scores (Wd128 on the scoring device)."""
    dev = Wd128["WE"].device
    q = torch.as_tensor(q, dtype=R64)
    X = prod.X(q).to(dev, torch.complex128)
    Hb = H_blocks(X)
    tau = [t.to(dev, torch.complex128) for t in T["tau"]]
    loss, eps = kms_eval(Hb, tau, T["beta"], Wd128)
    Hs = [h.to(dev, torch.complex128) for h in T["H"]]
    Hn = math.sqrt(sum(float(h.norm()) ** 2 for h in Hs))
    H_err = math.sqrt(sum(float((a - b).norm()) ** 2 for a, b in zip(Hb, Hs))) / Hn
    sv, sv_star = torch.linalg.svdvals(X), torch.linalg.svdvals(T["X"].to(dev, torch.complex128))
    # umegaki(τ‖σ_q) with log τ exact from the data and log σ_q = −βH_q − log Z_q
    _, logsig = gibbs_blocks(tuple(h.cpu() for h in Hb), T["beta"])
    umeg = sum(float(torch.trace(t @ (lt - ls)).real) for t, lt, ls in zip(T["tau"], T["logtau"], logsig))
    obs, obs_star = (dynamics.ProductConfig.action(*prod.C.fields(*prod.split(v)), 0.0)[1]
                     for v in (q, T["q"]))
    me, stat, _ = eeb_check(tau, Wd128, Hb, T["beta"], Dops)
    out = {"loss": loss, "eps": eps, "H_err": H_err,
           "config_err": float((q - T["q"]).norm() / T["q"].norm()),
           "spec_err": float((sv - sv_star).abs().max()),
           "obs_err": {k: float(abs(obs[k] - obs_star[k]) / max(abs(float(obs_star[k])), 1e-300)) for k in ("YM", "HK", "TrM")},
           "umegaki": umeg, "eeb_min_eig": me, "eeb_stat": stat,
           "lambda_max": float(max(torch.linalg.eigvalsh(h)[-1] for h in Hb))}
    if t_eeb is not None:
        out["eeb_accept"] = bool(me >= -t_eeb[0] and stat <= t_eeb[1])
    return out


# ---------------------------------------------------------------------------------------------------- training
def init_q(prod: Product, init, x0_zero=False):
    """G3's cold start 0.1·N(0, I) from seed `init`. G3b (x0_zero): the same draw with the gauge+base block set to exactly
    0, the common fixed point of the parity x ↦ −x and of the base-frame SO(4), so y₀ is identical to G3's."""
    q = 0.1 * torch.randn(prod.dim, generator=torch.Generator().manual_seed(init), dtype=R64)
    if x0_zero:
        q[:prod.nX] = 0.0
    return q


def train(prod: Product, T, Wd64, init, eta=0.1, stages=20, steps=100, lr=0.02, adam_eps=1e-30, device="cuda", log=None,
          x0_zero=False):
    """Continuation in complex64 on the GPU. Returns the endpoint q (float64) and the stage history."""
    q = init_q(prod, init, x0_zero).to(device, torch.float32).requires_grad_(True)
    B, X0 = prod.B.to(device, torch.complex64), prod.X0.to(device, torch.complex64)
    Hs = [h.to(device, torch.complex64) for h in T["H"]]
    Hn = math.sqrt(sum(float(h.norm()) ** 2 for h in Hs))
    opt = torch.optim.Adam([q], lr=lr, eps=adam_eps)
    hist = []
    for s, tau_s in data_path(T["tau"], eta, stages):
        tau = [t.to(device, torch.complex64) for t in tau_s]
        for _ in range(steps):
            loss = kms_loss(prod.X(q, B, X0), tau, s * T["beta"], Wd64) / s ** 2
            opt.zero_grad()
            loss.backward()
            opt.step()
        with torch.no_grad():
            Hb = H_blocks(prod.X(q, B, X0))
            herr = math.sqrt(sum(float((a - b).norm()) ** 2 for a, b in zip(Hb, Hs))) / Hn
        hist.append((round(s, 4), float(loss), herr))
        if log:
            log(f"      s {s:.4f}  loss {float(loss):.3e}  H err {herr:.3e}")
    return q.detach().to("cpu", R64), hist


# ---------------------------------------------------------------------------------------------------- checks and runs
def _log(f):
    def w(msg):
        print(msg, flush=True)
        with open(f, "a") as fh:
            fh.write(msg + "\n")
    return w


def checks(device="cuda"):
    """P1–P4, C1, C2. Writes runs/g3/checks.json and the gate verdict."""
    RUNS.mkdir(parents=True, exist_ok=True)
    log = _log(RUNS / "checks.log")
    t0 = time.time()
    prod = Product()
    log(f"G3 checks: dim q = {prod.dim} (∇ {prod.nX}, Higgs {prod.nH}), blocks {prod.half}")
    cfg = configs(prod)
    W = {"PS": build_window(prod, "PS", cfg[D0_SEED]), "F": build_window(prod, "F", cfg[D0_SEED]),
         "PS901": build_window(prod, "PS", cfg[D0_GENERIC])}
    for k, w in W.items():
        log(f"window {k}: |W| = {len(w['WE'])} + {len(w['WO'])} = {len(w['WE']) + len(w['WO'])}")
    res = {"windows": {k: [len(w["WE"]), len(w["WO"])] for k, w in W.items()}, "teachers": {}}
    part = RUNS / "checks_partial.json"
    if part.exists():
        res["teachers"] = {int(k): v for k, v in json.load(open(part))["teachers"].items()}
        log(f"resuming: teachers {sorted(res['teachers'])} already checked")
    for ts in TEACHER_SEEDS:
        if ts in res["teachers"]:
            continue
        T = teacher_data(prod, cfg[ts])
        r = {"beta": T["beta"], "lam_max": T["lam_max"], "q_norm": float(T["q"].norm())}
        log(f"\nteacher {ts}: β = {T['beta']:.4f} (λ_max(H*) = {T['lam_max']:.3f}), ‖q*‖ = {r['q_norm']:.3f}")
        # P1 path
        path = data_path(T["tau"])
        s, ts_ = path[4]
        g_s, _ = gibbs_blocks(T["H"], s * T["beta"])
        r["P1_path"] = max(float((a - b).norm()) for a, b in zip(ts_, g_s))
        JH = jacobian_H(prod, T)
        rH, sH, gapH = real_rank(JH)
        r["rank_H"], r["gap_H"] = rH, gapH
        log(f"  rank ∂H = {rH}/{prod.dim} (gap {gapH:.1e}, σ_min/σ_max {float(sH[-1] / sH[0]):.1e}); P1 path {r['P1_path']:.1e}")
        Tg, gres = gauge_tangent(prod, T["q"])
        rTg, _, _ = real_rank(Tg.T)
        r["dim_Tg"], r["Tg_residual"] = rTg, gres
        rH_Tg, _, _ = real_rank(JH @ Tg.T)
        r["rank_H_on_Tg"] = rH_Tg
        log(f"  gauge tangent: {len(Tg)} generators, dim T_g = {rTg}, projection residual {gres:.1e}; rank ∂H on T_g = {rH_Tg}")
        for wname in (("PS", "F", "PS901") if ts == 101 else ("PS", "F")):
            Wd = on_device(W[wname], device, torch.complex128)
            tau = [t.to(device, torch.complex128) for t in T["tau"]]
            Hb = [h.to(device, torch.complex128) for h in T["H"]]
            p1 = kms_eval(Hb, tau, T["beta"], Wd)[1]
            p4_zero = kms_eval(None, tau, T["beta"], Wd)[1]
            X0 = prod.X0.to(device, torch.complex128)
            p4_cold = kms_eval(H_blocks(X0), tau, T["beta"], Wd)[1]
            ranks = []
            for sk in (0, 1):
                S = sketch_elements(W[wname], 30, 7000 + sk, device, torch.complex128)
                J = sketch_jacobian(prod, T, S, device)
                if sk == 0 and wname == "PS" and ts == 101:     # validation against finite differences (3 directions)
                    g = torch.Generator().manual_seed(11)
                    fd = []
                    for _ in range(3):
                        v = torch.randn(prod.dim, generator=g, dtype=R64)
                        v /= v.norm()
                        h = 1e-5 * float(T["q"].norm())
                        Mp = sketch_defect(H_blocks(prod.X(T["q"] + h * v).to(device, torch.complex128)), tau, T["beta"], S)
                        Mm = sketch_defect(H_blocks(prod.X(T["q"] - h * v).to(device, torch.complex128)), tau, T["beta"], S)
                        d_fd = ((Mp - Mm) / (2 * h)).cpu()
                        d_lin = J @ v.to(J.dtype)
                        fd.append(float((d_fd - d_lin).norm() / d_lin.norm()))
                    r["fd_rel_err"] = fd
                    log(f"  linearisation vs finite differences: {[f'{e:.1e}' for e in fd]}")
                rk, sv, gap = real_rank(J)
                rTgK, _, _ = real_rank(torch.cat([J.real, J.imag]) @ Tg.T.to(R64), rel_tol=1e-8 * float(sv[0]) / float(
                    torch.linalg.svdvals(torch.cat([J.real, J.imag]) @ Tg.T.to(R64))[0]))
                ranks.append({"rank": rk, "gap": gap, "rank_on_Tg": rTgK, "sv_tail": [float(x) for x in (sv[max(rk - 3, 0):rk + 3] / sv[0])]})
                if sk == 0 and rk < rH:
                    _, _, Vh = torch.linalg.svd(torch.cat([J.real, J.imag]))
                    ker = Vh[rk:].T
                    dHb = JH @ ker
                    blind = torch.linalg.svdvals(dHb)
                    ranks[-1]["blind_dH_sv"] = [float(x) for x in blind / float(sH[0])]
            r[wname] = {"P1_eps": p1, "P4_eps_H0": p4_zero, "P4_eps_cold": p4_cold, "sketch": ranks}
            log(f"  [{wname}] P1 ε(H*) {p1:.1e}   P4 ε(H=0) {p4_zero:.1e}  ε(q=0) {p4_cold:.1e}   "
                f"KMS rank {[x['rank'] for x in ranks]} (gaps {[f'{x['gap']:.1e}' for x in ranks]}), on T_g {[x['rank_on_Tg'] for x in ranks]}")
            del Wd
            torch.cuda.empty_cache()
        res["teachers"][ts] = r
        with open(part, "w") as fh:
            json.dump(res, fh, indent=1, default=float)
    # C1 / C2 on the primary window
    res["C"] = c_checks(prod, cfg, W["PS"], device, log)
    res["gate"] = gate(res)
    log(f"\nGATE: {json.dumps(res['gate'])}\n(total {time.time() - t0:.0f} s)")
    with open(RUNS / "checks.json", "w") as fh:
        json.dump(res, fh, indent=1, default=float)
    return res


def c_checks(prod, cfg, W, device, log):
    out = {}
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        log(f"  teacher {ts}: C1/C2")
        JH = jacobian_H(prod, T)
        Hn = math.sqrt(sum(float(h.norm()) ** 2 for h in T["H"]))
        g = torch.Generator().manual_seed(17)
        dirs = [v / v.norm() for v in torch.randn(5, prod.dim, generator=g, dtype=R64)]
        r = {}
        # C1: complex64 loss floor and resolution, gradient agreement with complex128
        Wd = on_device(W, device, torch.complex64)
        tau64 = [t.to(device, torch.complex64) for t in T["tau"]]
        B64, X064 = prod.B.to(device, torch.complex64), prod.X0.to(device, torch.complex64)

        def loss_grad64(q):
            qq = q.to(device, torch.float32).requires_grad_(True)
            L = kms_loss(prod.X(qq, B64, X064), tau64, T["beta"], Wd)
            gr, = torch.autograd.grad(L, qq)
            return float(L), gr.double().cpu()
        floor, _ = loss_grad64(T["q"])
        pert = {}
        for h in H_LEVELS:
            pts = [T["q"] + (h * Hn / float((JH @ v).norm())) * v for v in dirs]
            pert[h] = pts
            lg = [loss_grad64(p) for p in pts]
            r[h] = {"ratio": [L / floor for L, _ in lg], "g64": [gr for _, gr in lg]}
        del Wd
        torch.cuda.empty_cache()
        Wd = on_device(W, device, torch.complex128)
        tau = [t.to(device, torch.complex128) for t in T["tau"]]
        B128, X0128 = prod.B.to(device, torch.complex128), prod.X0.to(device, torch.complex128)
        for h in H_LEVELS:
            cos, eps = [], []
            for p, g64 in zip(pert[h], r[h]["g64"]):
                qq = p.to(device).requires_grad_(True)
                L = kms_loss(prod.X(qq, B128, X0128), tau, T["beta"], Wd, chunk=48)
                g128, = torch.autograd.grad(L, qq)
                g128 = g128.cpu()
                cos.append(float(g64 @ g128 / (g64.norm() * g128.norm())))
                eps.append(kms_eval(H_blocks(prod.X(p).to(device, torch.complex128)), tau, T["beta"], Wd)[1])
            r[h]["cos"], r[h]["eps"] = cos, eps
            r[h]["pass"] = bool(min(r[h]["ratio"]) >= 100 and min(cos) >= 0.9)
            del r[h]["g64"]
            log(f"  teacher {ts} C1 h = {h:.0e}: loss ratio vs floor (min) {min(r[h]['ratio']):.1e}, grad cos (min) {min(cos):.4f}, "
                f"ε median {float(np.median(eps)):.2e}  → {'pass' if r[h]['pass'] else 'FAIL'}")
        h_thr = next((h for h in H_LEVELS if r[h]["pass"]), None)
        r["floor64"], r["h_thr"] = floor, h_thr
        # C2: EEB port
        Hb = [h.to(device, torch.complex128) for h in T["H"]]
        me_t, st_t, Dops = eeb_check(tau, Wd, Hb, T["beta"])
        r["C2_teacher"] = (me_t, st_t)
        if h_thr is not None:
            viol = [eeb_check(tau, Wd, H_blocks(prod.X(p).to(device, torch.complex128)), T["beta"], Dops) for p in pert[h_thr]]
            r["t_eeb"] = (max(0.0, -min(v[0] for v in viol)), max(v[1] for v in viol))
            r["eps_thr"] = float(np.median(r[h_thr]["eps"]))
            me_c, st_c, _ = eeb_check(tau, Wd, H_blocks(prod.X0.to(device, torch.complex128)), T["beta"], Dops)
            r["C2_cold"] = (me_c, st_c)
            r["C2_pass"] = bool(me_t >= -1e-9 and st_t <= 1e-9 and (me_c < -r["t_eeb"][0] or st_c > r["t_eeb"][1]))
            log(f"  teacher {ts} C2: teacher (min eig {me_t:+.1e}, stat {st_t:.1e}); t_EEB {r['t_eeb'][0]:.1e}/{r['t_eeb'][1]:.1e}; "
                f"cold start (min eig {me_c:+.1e}, stat {st_c:.1e}) → {'pass' if r['C2_pass'] else 'FAIL'}")
        out[ts] = r
        del Wd
        torch.cuda.empty_cache()
    return out


def gate(res):
    g = {}
    tr = res["teachers"]
    g["P1"] = all(t["PS"]["P1_eps"] <= 1e-12 and t["F"]["P1_eps"] <= 1e-12 and t["P1_path"] <= 1e-12 for t in tr.values())
    g["P4"] = all(t[w]["P4_eps_H0"] > 1e-6 and t[w]["P4_eps_cold"] > 1e-6 for t in tr.values() for w in ("PS", "F"))
    g["sketch_agree"] = all(len({x["rank"] for x in t[w]["sketch"]}) == 1 for t in tr.values() for w in ("PS", "F"))
    g["P3_PS"] = all(t["PS"]["sketch"][0]["rank"] == t["rank_H"] for t in tr.values())
    g["P2_PS"] = all(t["PS"]["sketch"][0]["rank_on_Tg"] == t["rank_H_on_Tg"] for t in tr.values())
    g["C1"] = all(c["h_thr"] is not None for c in res["C"].values())
    g["C2"] = all(c.get("C2_pass", False) for c in res["C"].values())
    g["train"] = g["P1"] and g["P4"] and g["C1"] and g["C2"]
    return g


def train_all(device="cuda"):
    log = _log(RUNS / "train.log")
    chk = json.load(open(RUNS / "checks.json"))
    if not chk["gate"]["train"]:
        log("gate closed; no training")
        return
    prod = Product()
    cfg = configs(prod)
    W = build_window(prod, "PS", cfg[D0_SEED])
    out = {}
    f = RUNS / "train.json"
    if f.exists():
        out = json.load(open(f))
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        c = chk["C"][str(ts)]
        for init in INITS:
            key = f"{ts}/{init}"
            if key in out:
                continue
            Wd = on_device(W, device, torch.complex64)
            t = time.time()
            log(f"teacher {ts} init {init}: training (β = {T['beta']:.4f})")
            q, hist = train(prod, T, Wd, init, device=device, log=log)
            del Wd
            torch.cuda.empty_cache()
            Wd = on_device(W, device, torch.complex128)
            sc = score(prod, T, q, Wd, t_eeb=tuple(c["t_eeb"]))
            del Wd
            torch.cuda.empty_cache()
            sc["history"], sc["seconds"] = hist, time.time() - t
            sc["reading"] = reading(sc, c)
            out[key] = sc
            np.save(RUNS / f"q_{ts}_{init}.npy", q.numpy())
            log(f"   → {sc['reading']}: ε {sc['eps']:.2e} (thr {c['eps_thr']:.1e})  H err {sc['H_err']:.2e} (thr {c['h_thr']:.0e})"
                f"  config err {sc['config_err']:.2e}  spec err {sc['spec_err']:.2e}  umegaki {sc['umegaki']:.2e}"
                f"  EEB {'ACCEPT' if sc['eeb_accept'] else 'reject'} ({sc['eeb_min_eig']:+.1e}, {sc['eeb_stat']:.1e})  [{sc['seconds']:.0f} s]")
            with open(f, "w") as fh:
                json.dump(out, fh, indent=1, default=float)


def reading(sc, c):
    zero, right = sc["eps"] <= c["eps_thr"], sc["H_err"] <= c["h_thr"]
    acc = sc.get("eeb_accept")
    if zero and right and acc:
        return "IDENTIFIED"
    if right and not acc:
        return "correct point rejected by EEB (tolerance)"
    if not right and acc:
        return "FALSE ACCEPT"
    if zero and not right:
        return "spurious zero at training precision"
    return "stuck"


G3B_STAGES = (("102/0", "102/2", "103/2"), ("101/0", "101/1", "101/2", "102/1", "103/0", "103/1"))


def c3_checks(prod, cfg, W, device, log):
    """C3a–c at stage s₁ (complex128): the x-gradient at (0, y₀) and at G3's original start (x₀, y₀)."""
    Wd = on_device(W, device, torch.complex128)
    B, X0 = prod.B.to(device, torch.complex128), prod.X0.to(device, torch.complex128)
    out = {}
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        s1, tau1 = data_path(T["tau"])[0]
        tau = [t.to(device, torch.complex128) for t in tau1]
        xs = T["q"][:prod.nX]
        for init in INITS:
            r = {}
            for tag, x0z in (("plane", True), ("G3", False)):
                qq = init_q(prod, init, x0z).to(device).requires_grad_(True)
                L = kms_loss(prod.X(qq, B, X0), tau, s1 * T["beta"], Wd, chunk=48) / s1 ** 2
                g, = torch.autograd.grad(L, qq)
                gx = g[:prod.nX].cpu()
                r[tag] = {"grad_x_norm": float(gx.norm()), "grad_y_norm": float(g[prod.nX:].norm()),
                          "cos_flow": float(-gx @ xs / (gx.norm() * xs.norm())),
                          "cos_adam": float(-torch.sign(gx) @ xs / (math.sqrt(len(gx)) * xs.norm()))}
            out[f"{ts}/{init}"] = r
            log(f"  C3 {ts}/{init}: plane ‖∇_x‖ {r['plane']['grad_x_norm']:.2e} cos(−∇,x*) {r['plane']['cos_flow']:+.3f} "
                f"(Adam {r['plane']['cos_adam']:+.3f})   |   G3 start cos(−∇,x*) {r['G3']['cos_flow']:+.3f} (Adam {r['G3']['cos_adam']:+.3f})")
    return out


def train_g3b(device="cuda"):
    """C3 checks, then the runs with x₀ = 0 (stuck cases first, then the six others)."""
    log = _log(RUNS / "train_g3b.log")
    chk = json.load(open(RUNS / "checks.json"))
    prod = Product()
    cfg = configs(prod)
    W = build_window(prod, "PS", cfg[D0_SEED])
    f = RUNS / "train_g3b.json"
    out = json.load(open(f)) if f.exists() else {}
    if "C3" not in out:
        out["C3"] = c3_checks(prod, cfg, W, device, log)
        a = all(v["plane"]["grad_x_norm"] > 0 for v in out["C3"].values())
        b = all(v["plane"]["cos_flow"] > 0 for v in out["C3"].values())
        stuck = sorted(out["C3"], key=lambda k: out["C3"][k]["G3"]["cos_flow"])[:3]
        out["C3_verdict"] = {"C3a": a, "C3b": b, "C3c_lowest_three": stuck,
                             "C3c": sorted(stuck) == sorted(("102/0", "102/2", "103/2"))}
        log(f"C3 verdict: {out['C3_verdict']}")
        with open(f, "w") as fh:
            json.dump(out, fh, indent=1, default=float)
        torch.cuda.empty_cache()
    if not out["C3_verdict"]["C3a"]:
        log("C3a failed: the plane x = 0 is a critical point; no training (gate)")
        return
    for stage in G3B_STAGES:
        for key in stage:
            if key in out:
                continue
            ts, init = (int(v) for v in key.split("/"))
            T = teacher_data(prod, cfg[ts])
            c = chk["C"][str(ts)]
            Wd = on_device(W, device, torch.complex64)
            t = time.time()
            log(f"G3b {key}: training from x₀ = 0 (β = {T['beta']:.4f})")
            q, hist = train(prod, T, Wd, init, device=device, log=log, x0_zero=True)
            del Wd
            torch.cuda.empty_cache()
            Wd = on_device(W, device, torch.complex128)
            sc = score(prod, T, q, Wd, t_eeb=tuple(c["t_eeb"]))
            del Wd
            torch.cuda.empty_cache()
            sc["history"], sc["seconds"] = hist, time.time() - t
            sc["reading"] = reading(sc, c)
            out[key] = sc
            np.save(RUNS / f"q_g3b_{ts}_{init}.npy", q.numpy())
            log(f"   → G3b {key} {sc['reading']}: ε {sc['eps']:.2e} (thr {c['eps_thr']:.1e})  H err {sc['H_err']:.2e}"
                f"  config err {sc['config_err']:.2e}  spec err {sc['spec_err']:.2e}  umegaki {sc['umegaki']:.2e}"
                f"  EEB {'ACCEPT' if sc['eeb_accept'] else 'reject'} ({sc['eeb_min_eig']:+.1e}, {sc['eeb_stat']:.1e})  [{sc['seconds']:.0f} s]")
            with open(f, "w") as fh:
                json.dump(out, fh, indent=1, default=float)


class Klein:
    """The candidate Klein four-group of the G3 mirrors (each claim is checked numerically in `klein_checks`).
    T = γ_B ⊗ 1 ⊗ M (M = the Majorana part of D_F), Φ_Y = Φ − M. With U_L = 1 − 2P_L (−1 on left-handed particles and
    antiparticles; = π(v)Jπ(v)J⁻¹ for v = −1 ∈ SU(2)_L):
        σ_x: x ↦ −x                       (conjugation by γ_B ⊗ 1: the spin lift of −1 ∈ SO(4))
        σ_y: Φ_Y ↦ −Φ_Y, i.e. y ↦ −2y_Y − y  (conjugation by 1 ⊗ U_L: a central gauge transformation)
        σ = σ_x σ_y: D ↦ Ω D Ω, Ω = γ_B ⊗ U_L, so D(σq) = −D(q) + 2T."""

    def __init__(self, prod: Product):
        P, th = prod.P, prod.theta
        self.prod = prod
        thM = torch.zeros_like(th)
        thM[8:] = th[8:]
        self.M_MF = torch.kron(P.IM, P.D_F(thM))
        self.Y_MF = torch.kron(P.IM, P.D_F(th - thM))
        self.T = torch.kron(P.gamma_B, self.M_MF)
        PL = admissible.sector_projector(1, (0, 1), range(4)) + admissible.sector_projector(2, range(4), (0, 1))
        self.UL_F = torch.as_tensor(fuzzy.to_complex_linear(np.eye(64) - 2 * PL), dtype=CT)
        self.UL = torch.kron(P.IV, torch.kron(P.IM, self.UL_F))
        self.GB = torch.kron(P.gamma_B, torch.eye(len(self.M_MF), dtype=CT))
        self.Omega = self.GB @ self.UL
        K = torch.stack([h + P.J_conj(h, P.U_MF) for h in prod.C.Hb])          # y ↦ h + JhJ⁻¹ (linear)
        Kr = _realvec(K).T
        self.yY = torch.linalg.lstsq(Kr, _realvec(self.Y_MF[None])[0][:, None], driver="gelsd").solution[:, 0]
        self.yY_res = float((Kr @ self.yY - _realvec(self.Y_MF[None])[0]).norm() / self.Y_MF.norm())

    def act(self, g, q):
        x, y = q[:self.prod.nX], q[self.prod.nX:]
        if g in ("sx", "s"):
            x = -x
        if g in ("sy", "s"):
            y = -2 * self.yY - y
        return torch.cat([x, y])

    def q_T(self):
        return torch.cat([torch.zeros(self.prod.nX, dtype=R64), -self.yY])


def klein_checks(device="cuda"):
    """Checks the Klein-group description on existing objects (no training): premises, unitary equivalence,
    breaking sizes, mirror losses along the data path, endpoint distances and the gradient at q_T."""
    log = _log(RUNS / "klein.log")
    prod = Product()
    cfg = configs(prod)
    P, K = prod.P, Klein(prod)
    out = {}
    nrm = lambda A: float(A.norm())
    # premises on F
    UF, GF, piF = K.UL_F, P.GF, P.piF
    MF = P.D_F(torch.cat([torch.zeros(8, dtype=R64), prod.theta[8:]]))
    YF = P.D_F(torch.cat([prod.theta[:8], torch.zeros(2, dtype=R64)]))
    pre = {"[U_L,π_F]": max(nrm(UF @ a - a @ UF) for a in piF),
           "[U_L,J_F]": nrm(UF @ P.UF - P.UF @ UF.conj()),
           "[U_L,Γm]": nrm(UF @ GF - GF @ UF),
           "{U_L,Y_F}/‖Y_F‖": nrm(UF @ YF + YF @ UF) / nrm(YF),
           "[U_L,M]/‖M‖": nrm(UF @ MF - MF @ UF) / nrm(MF),
           "Y in Higgs span (rel res)": K.yY_res}
    Bfull = [prod.dirac(e) - prod.dirac(torch.zeros(prod.dim, dtype=R64)) for e in torch.eye(prod.dim, dtype=R64)]
    acT = [nrm(K.T @ B + B @ K.T) / nrm(B) for B in Bfull]
    pre["max ‖{T,B_k}‖/‖B_k‖, x-dirs"] = max(acT[:prod.nX])
    pre["max ‖{T,B_k}‖/‖B_k‖, y-dirs"] = max(acT[prod.nX:])
    pre["#y-dirs with ‖{T,B_k}‖/‖B_k‖ > 1e-12"] = sum(a > 1e-12 for a in acT[prod.nX:])
    D0 = prod.dirac(K.q_T())
    pre["‖D(q_T) − T‖/‖T‖"] = nrm(D0 - K.T) / nrm(K.T)
    # structure: Ω vs algebra, J, γ
    U = P.U                                                                     # J = U·conj on the full space
    algs = [torch.kron(P.IV, a) for a in algebra_ops(prod, "PS")]
    pre["max ‖[Ω, π(a)]‖ (A_PS window algebra)"] = max(nrm(K.Omega @ a - a @ K.Omega) for a in algs)
    pre["‖ΩJ − JΩ‖"] = nrm(K.Omega @ U - U @ K.Omega.conj())
    pre["‖[Ω, γ]‖"] = nrm(K.Omega @ P.G - P.G @ K.Omega)
    pre["‖Ω² − 1‖"] = nrm(K.Omega @ K.Omega - torch.eye(len(U), dtype=CT))
    out["premises"] = pre
    for k, v in pre.items():
        log(f"premise  {k}: {v:.2e}")
    # per teacher: unitary equivalence and breaking sizes
    Wps = build_window(prod, "PS", cfg[D0_SEED])
    Wd = on_device(Wps, device, torch.complex64)
    B64, X064 = prod.B.to(device, torch.complex64), prod.X0.to(device, torch.complex64)
    chk = json.load(open(RUNS / "checks.json"))
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        q = T["q"]
        Ds = prod.dirac(q)
        Hs = Ds @ Ds
        r = {}
        for g, Ug in (("sx", K.GB), ("sy", K.UL), ("s", K.Omega)):
            Dg = prod.dirac(K.act(g, q))
            Hg = Dg @ Dg
            r[g] = {"unitary_eq": nrm(Ug @ Ds @ Ug.conj().T - Dg) / nrm(Ds), "dH": nrm(Hg - Hs) / nrm(Hs)}
        Mt = K.M_MF
        Phi = prod.C.fields(*prod.split(q))[1]
        PhiY = Phi - Mt
        r["2‖{M,Φ_Y}‖·4/‖H*‖ (predicted dH for σ)"] = 2 * nrm(torch.kron(P.IV, Mt @ PhiY + PhiY @ Mt)) / nrm(Hs)
        r["‖Φ_Y*‖/‖Φ*‖"] = nrm(PhiY) / nrm(Phi)
        log(f"\nteacher {ts}: " + "  ".join(f"{g}: ‖U D* U* − D(g q*)‖ {r[g]['unitary_eq']:.1e}, ‖ΔH‖/‖H*‖ {r[g]['dH']:.3e}" for g in ("sx", "sy", "s"))
            + f"   (2‖{{M,Φ_Y}}‖/‖H*‖ {r['2‖{M,Φ_Y}‖·4/‖H*‖ (predicted dH for σ)']:.3e}; ‖Φ_Y*‖/‖Φ*‖ {r['‖Φ_Y*‖/‖Φ*‖']:.3f})")
        # mirror losses along the data path vs the h_thr-level loss at the same s
        path = data_path(T["tau"])
        JH = jacobian_H(prod, T)
        Hn = math.sqrt(sum(float(h.norm()) ** 2 for h in T["H"]))
        g_ = torch.Generator().manual_seed(17)
        dirs = [v / v.norm() for v in torch.randn(5, prod.dim, generator=g_, dtype=R64)]
        h = chk["C"][str(ts)]["h_thr"]
        pert = [q + (h * Hn / float((JH @ v).norm())) * v for v in dirs]
        rows = []
        with torch.no_grad():
            for i in (0, 2, 4, 6, 9, 15, 20):
                s_, tau_s = path[i]
                tau = [t.to(device, torch.complex64) for t in tau_s]
                L = lambda qq: float(kms_loss(prod.X(qq.to(device, torch.float32), B64, X064), tau, s_ * T["beta"], Wd) / s_ ** 2)
                Lthr = float(np.median([L(p) for p in pert]))
                vals = {g: L(K.act(g, q)) for g in ("sx", "sy", "s")}
                rows.append({"s": s_, "L_thr": Lthr, **vals})
                log(f"  s {s_:.4f}: L at h_thr-perturbed teacher {Lthr:.2e} | σ_x {vals['sx']:.2e} ({vals['sx'] / Lthr:.1e}×)"
                    f"  σ_y {vals['sy']:.2e} ({vals['sy'] / Lthr:.1e}×)  σ {vals['s']:.2e} ({vals['s'] / Lthr:.1e}×)")
        r["path"] = rows
        out[ts] = r
    del Wd
    torch.cuda.empty_cache()
    # endpoints of G3 and G3b against all four images of their teacher (H err and D distance), and Klein re-scoring
    res = {}
    for tag, fname, pre_ in (("G3", "train.json", "q_"), ("G3b", "train_g3b.json", "q_g3b_")):
        js = json.load(open(RUNS / fname))
        for key in [k for k in js if "/" in k]:
            ts, init = key.split("/")
            T = teacher_data(prod, cfg[int(ts)])
            qe = torch.as_tensor(np.load(RUNS / f"{pre_}{ts}_{init}.npy"))
            Xe = prod.X(qe)
            He = H_blocks(Xe)
            De = prod.dirac(qe)
            d = {}
            for g in ("e", "sx", "sy", "s"):
                qg = T["q"] if g == "e" else K.act(g, T["q"])
                Hg = H_blocks(prod.X(qg))
                Hn = math.sqrt(sum(float(x.norm()) ** 2 for x in Hg))
                d[g] = {"H_err": math.sqrt(sum(float((a - b).norm()) ** 2 for a, b in zip(He, Hg))) / Hn,
                        "D_dist": nrm(De - prod.dirac(qg)) / nrm(prod.dirac(T["q"]))}
            best = min(d, key=lambda g: d[g]["H_err"])
            res[f"{tag} {key}"] = {"reading": js[key]["reading"], "dist": d, "best": best}
            log(f"{tag} {key:5s} {js[key]['reading'][:10]:10s} " + "  ".join(f"{g}: H {d[g]['H_err']:.3f} D {d[g]['D_dist']:.3f}" for g in ("e", "sx", "sy", "s"))
                + f"   → nearest image {best}")
    out["endpoints"] = res
    # the gradient at q_T (stage s₁), complex64 vs complex128
    grads = {}
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        s1, tau1 = data_path(T["tau"])[0]
        gg = {}
        for dt, ch in ((torch.complex64, 128), (torch.complex128, 48)):
            Wd = on_device(Wps, device, dt)
            B_, X0_ = prod.B.to(device, dt), prod.X0.to(device, dt)
            qq = K.q_T().to(device, torch.float32 if dt == torch.complex64 else R64).requires_grad_(True)
            L = kms_loss(prod.X(qq, B_, X0_), [t.to(device, dt) for t in tau1], s1 * T["beta"], Wd, chunk=ch) / s1 ** 2
            g1, = torch.autograd.grad(L, qq)
            gg[str(dt)] = g1.double().cpu()
            del Wd
            torch.cuda.empty_cache()
        g64, g128 = gg["torch.complex64"], gg["torch.complex128"]
        dy = (T["q"] - K.q_T())[prod.nX:]
        grads[ts] = {"x_share": float(g128[:prod.nX].norm() / g128.norm()),
                     "cos_y_to_teacher": float(-g128[prod.nX:] @ dy / (g128[prod.nX:].norm() * dy.norm())),
                     "cos_64_128": float(g64 @ g128 / (g64.norm() * g128.norm())), "norm": float(g128.norm())}
        log(f"q_T gradient, teacher {ts}: ‖∇_x‖/‖∇‖ {grads[ts]['x_share']:.2e}  cos(−∇_y, y* − y_T) {grads[ts]['cos_y_to_teacher']:+.3f}"
            f"  cos(∇64, ∇128) {grads[ts]['cos_64_128']:.4f}  ‖∇‖ {grads[ts]['norm']:.2e}")
    out["qT_grad"] = grads
    with open(RUNS / "klein.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def factorization_test(device="cuda", steps=6000, lr=0.02):
    """Discriminates the source of the G3/G3b spurious minima (diagnostic; teacher knowledge used): plain factorisation
    min_q ‖D(q)² − H*‖² / ‖H*‖² from the SAME 18 starts (G3 and G3b inits), no KMS, Adam as in G3. If it lands in the
    same minima, they are intrinsic to the fold q ↦ D(q)²; if not, the KMS window creates them."""
    log = _log(RUNS / "factorization.log")
    prod = Product()
    cfg = configs(prod)
    K = Klein(prod)
    B, X0 = prod.B.to(device, torch.complex128), prod.X0.to(device, torch.complex128)
    g3, g3b = json.load(open(RUNS / "train.json")), json.load(open(RUNS / "train_g3b.json"))
    out = {}
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        Hs = [h.to(device, torch.complex128) for h in T["H"]]
        Hn2 = sum(float(h.norm()) ** 2 for h in Hs)
        images = {g: (T["q"] if g == "e" else K.act(g, T["q"])) for g in ("e", "sx", "sy", "s")}
        for init in INITS:
            for tag, x0z, kms in (("G3", False, g3), ("G3b", True, g3b)):
                q = init_q(prod, init, x0z).to(device).requires_grad_(True)
                opt = torch.optim.Adam([q], lr=lr, eps=1e-30)
                for _ in range(steps):
                    Hb = H_blocks(prod.X(q, B, X0))
                    L = sum(((a - b).abs() ** 2).sum() for a, b in zip(Hb, Hs)) / Hn2
                    opt.zero_grad()
                    L.backward()
                    opt.step()
                qe = q.detach().cpu()
                De = prod.dirac(qe)
                d = {g: float((De - prod.dirac(qg)).norm() / prod.dirac(T["q"]).norm()) for g, qg in images.items()}
                key = f"{ts}/{init}"
                out[f"{tag} {key}"] = {"H_err": math.sqrt(float(L)), "D_dist": d, "kms_reading": kms[key]["reading"]}
                log(f"{tag} {key}: factorisation H err {math.sqrt(float(L)):.2e}  D-dist e {d['e']:.3f} sx {d['sx']:.3f} sy {d['sy']:.3f} s {d['s']:.3f}"
                    f"   (KMS run: {kms[key]['reading']})")
    with open(RUNS / "factorization.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def isotypic_parts(K: "Klein", H):
    """Components of H by parity under (Ad γ_B, Ad U_L): ¼ Σ_g χ(g) g H g (both generators are Hermitian involutions)."""
    a, b, c, d = H, K.GB @ H @ K.GB, K.UL @ H @ K.UL, K.Omega @ H @ K.Omega
    return {"++": (a + b + c + d) / 4, "+-": (a + b - c - d) / 4, "-+": (a - b + c - d) / 4, "--": (a - b - c + d) / 4}


def _lstsq_real(cols, target):
    """Minimum-norm real least squares for complex columns: returns (coefficients, relative residual)."""
    A = torch.stack([torch.cat([c.reshape(-1).real, c.reshape(-1).imag]) for c in cols], 1)
    t = torch.cat([target.reshape(-1).real, target.reshape(-1).imag])
    sol = torch.linalg.lstsq(A, t[:, None], driver="gelsd").solution[:, 0]
    return sol, float((A @ sol - t).norm() / t.norm())


def isotypic_init(prod: Product, K: "Klein", T, H=None):
    """Initialiser from H*: y_ν from the (+,−) component, then x from the L–ν_R blocks of the (−,−) component.
    G3-S passes H = Ĥ (full operator); T["q"] then enters only the scores (cos, anticomm_err)."""
    P = prod.P
    if H is None:
        Ds = prod.dirac(T["q"])
        H = Ds @ Ds
    parts = isotypic_parts(K, H)
    out = {"mp_rel": float(parts["-+"].norm() / H.norm())}
    Kk = [h + P.J_conj(h, P.U_MF) for h in prod.C.Hb]
    M, Y = K.M_MF, K.Y_MF
    cols_y = [torch.kron(P.IV, M @ k + k @ M) for k in Kk]
    y_nu, out["res_y"] = _lstsq_real(cols_y, parts["+-"] - torch.kron(P.IV, M @ Y + Y @ M))
    PhiY = Y + torch.einsum("k,kab->ab", y_nu.to(CT), torch.stack(Kk))
    PhiY_star = prod.C.fields(*prod.split(T["q"]))[1] - M
    out["anticomm_err"] = float((M @ PhiY + PhiY @ M - (M @ PhiY_star + PhiY_star @ M)).norm() / (M @ PhiY_star + PhiY_star @ M).norm())
    Ay = torch.kron(P.gamma_B, PhiY)
    PL = admissible.sector_projector(1, (0, 1), range(4)) + admissible.sector_projector(2, range(4), (0, 1))
    PN = admissible.sector_projector(1, (2,), (0,)) + admissible.sector_projector(2, (0,), (2,))
    dL = torch.kron(torch.ones(4 * N * N, dtype=R64), torch.as_tensor(np.diag(fuzzy.to_complex_linear(PL)).real))
    dN = torch.kron(torch.ones(4 * N * N, dtype=R64), torch.as_tensor(np.diag(fuzzy.to_complex_linear(PN)).real))
    Li, Ni = torch.nonzero(dL > 0.5).flatten(), torch.nonzero(dN > 0.5).flatten()
    mask = lambda Z: torch.cat([Z[Li][:, Ni].reshape(-1), Z[Ni][:, Li].reshape(-1)])
    D0 = prod.dirac(torch.zeros(prod.dim, dtype=R64))
    cols_x = []
    for k in range(prod.nX):
        Bk = prod.dirac(torch.eye(prod.dim, dtype=R64)[k]) - D0
        cols_x.append(mask(Bk @ Ay + Ay @ Bk))
    x_init, out["res_x"] = _lstsq_real(cols_x, mask(parts["--"]))
    xs, ys = T["q"][:prod.nX], T["q"][prod.nX:]
    out["cos_x"] = float(x_init @ xs / (x_init.norm() * xs.norm()))
    out["norm_ratio_x"] = float(x_init.norm() / xs.norm())
    out["cos_y"] = float(y_nu @ ys / (y_nu.norm() * ys.norm()))
    out["blocks"] = [len(Li), len(Ni)]
    return torch.cat([x_init, y_nu]), out


def g3f_test(device="cuda", steps=6000, lr=0.02, noise=1e-3, seeds=(0, 1, 2)):
    """Isotypic initialiser, then plain factorisation refinement; control from (−x_init, y_ν)."""
    log = _log(RUNS / "g3f.log")
    prod = Product()
    cfg = configs(prod)
    K = Klein(prod)
    B, X0 = prod.B.to(device, torch.complex128), prod.X0.to(device, torch.complex128)
    out = {}
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        q0, info = isotypic_init(prod, K, T)
        log(f"teacher {ts}: (−,+)/‖H*‖ {info['mp_rel']:.1e}   y-solve residual {info['res_y']:.1e} ({{M,Φ_Y}} reproduced to {info['anticomm_err']:.1e})"
            f"   x-solve residual {info['res_x']:.1e} (blocks L {info['blocks'][0]}, N {info['blocks'][1]})"
            f"   cos(x_init, x*) {info['cos_x']:+.3f} (‖x_init‖/‖x*‖ {info['norm_ratio_x']:.3f})   cos(y_ν, y*) {info['cos_y']:+.3f}")
        Hs = [h.to(device, torch.complex128) for h in T["H"]]
        Hn2 = sum(float(h.norm()) ** 2 for h in Hs)
        images = {g: (T["q"] if g == "e" else K.act(g, T["q"])) for g in ("e", "sx", "sy", "s")}
        runs = {}
        starts = [(f"seed {sd}", q0 + noise * torch.randn(prod.dim, generator=torch.Generator().manual_seed(sd), dtype=R64)) for sd in seeds]
        starts.append(("control (−x_init)", torch.cat([-q0[:prod.nX], q0[prod.nX:]]) + noise * torch.randn(prod.dim, generator=torch.Generator().manual_seed(0), dtype=R64)))
        for name, qs in starts:
            q = qs.clone().to(device).requires_grad_(True)
            opt = torch.optim.Adam([q], lr=lr, eps=1e-30)
            for _ in range(steps):
                L = sum(((a - b).abs() ** 2).sum() for a, b in zip(H_blocks(prod.X(q, B, X0)), Hs)) / Hn2
                opt.zero_grad()
                L.backward()
                opt.step()
            De = prod.dirac(q.detach().cpu())
            d = {g: float((De - prod.dirac(qg)).norm() / prod.dirac(T["q"]).norm()) for g, qg in images.items()}
            runs[name] = {"H_err": math.sqrt(float(L)), "D_dist": d}
            log(f"   {name:18s}: H err {math.sqrt(float(L)):.2e}   D-dist e {d['e']:.2e}  sx {d['sx']:.3f}  sy {d['sy']:.3f}  s {d['s']:.3f}")
        out[ts] = {"init": info, "runs": runs}
    n_ok = sum(r["H_err"] <= 1e-4 and r["D_dist"]["e"] <= 1e-3 for v in out.values() for k, r in v["runs"].items() if k.startswith("seed"))
    log(f"G3-F verdict: {n_ok}/{len(TEACHER_SEEDS) * len(seeds)} reach the teacher (H err ≤ 1e-4, D-dist ≤ 1e-3)")
    with open(RUNS / "g3f.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def g3s_commutant_check(device="cuda", n_random=6, terms=8, seed=0):
    """G3-S necessary condition: the window's commutant W′ and whether H* commutes with it.
    (a) quick: 1⊗R(M_N)⊗1 against every window element and against H*;
    (b) full W′ inside the algebra commutant End(V) ⊗ R(M_N) ⊗ π_PS(A_PS)′ (3072 complex dims), cut by n_random generic
        one-forms of D₀, via the null space of a Gram matrix; then the same for the bimodule window W ∪ JWJ⁻¹."""
    log = _log(RUNS / "g3s.log")
    prod = Product()
    cfg = configs(prod)
    P = prod.P
    W = build_window(prod, "PS", cfg[D0_SEED])
    nrm = lambda A: float(A.norm())
    # (a) right action R(M_N) against the window (in γ-blocks) and against H*
    units = []
    for i in range(N):
        for j in range(N):
            m = torch.zeros(N, N, dtype=CT)
            m[i, j] = 1
            units.append(m)
    worst_w = 0.0
    for m in units:
        R = torch.kron(P.IV, torch.kron(P.R(m), P.IF))
        Rp, Rm, Rpm, Rmp = prod.blocks(R)
        assert nrm(Rpm) + nrm(Rmp) < 1e-14
        for w in W["WE"]:
            worst_w = max(worst_w, nrm(Rp @ w[0] - w[0] @ Rp) + nrm(Rm @ w[1] - w[1] @ Rm))
        for w in W["WO"]:
            worst_w = max(worst_w, nrm(Rp @ w[0] - w[0] @ Rm) + nrm(Rm @ w[1] - w[1] @ Rp))
    log(f"(a) max ‖[1⊗R(m)⊗1, w]‖ over the window (m matrix units): {worst_w:.2e}")
    for ts in TEACHER_SEEDS:
        D = prod.dirac(torch.as_tensor(cfg[ts]))
        H = D @ D
        v = max(nrm(H @ torch.kron(P.IV, torch.kron(P.R(m), P.IF)) - torch.kron(P.IV, torch.kron(P.R(m), P.IF)) @ H) for m in units)
        log(f"(a) teacher {ts}: max ‖[H*, 1⊗R(m)⊗1]‖/‖H*‖ = {v / nrm(H):.3e}")
    # (b) the full commutant. Basis of π_PS(A_PS)′ on F (complex 32×32): null space of Y ↦ ([Y, π(a)])_a
    piPS = torch.as_tensor(fuzzy.to_complex_linear(admissible.pati_salam_action().astype(float)), dtype=CT)
    n = piPS.shape[-1]
    # Memory: an SVD of the stacked 40960×1024 constraint matrix with full_matrices=True would need 26.8 GB for U
    # alone. Accumulate the 1024×1024 Gram instead (16 MB per term).
    E = torch.eye(n * n, dtype=CT).reshape(n * n, n, n)
    GF = torch.zeros(n * n, n * n, dtype=CT)
    for a in piPS:
        Ca = torch.stack([(e @ a - a @ e).reshape(-1) for e in E], 1)              # (n², n²), 16 MB
        GF += Ca.conj().T @ Ca
    wF, VF = torch.linalg.eigh(0.5 * (GF + GF.mH))
    CF = VF[:, wF <= 1e-12 * wF[-1]].T.reshape(-1, n, n)
    log(f"(b) dim π_PS(A_PS)′ on F = {len(CF)}")
    Yalg = torch.stack([torch.kron(P.R(m), c) for m in units for c in CF])          # commutant on M⊗F
    gam = list(P.gamma) + [P.gamma_B]
    Ev = torch.eye(16, dtype=CT).reshape(16, 4, 4)                                   # matrix units of End(V)
    alpha = torch.stack([torch.stack([(e @ g).reshape(-1) for g in gam]) for e in Ev])   # (e, c, g): E_e Γ_c
    beta = torch.stack([torch.stack([(g @ e).reshape(-1) for g in gam]) for e in Ev])    # (e, c, g): Γ_c E_e
    A = algebra_ops(prod, "PS")
    nab, Phi = prod.C.fields(*prod.split(torch.as_tensor(cfg[D0_SEED])))
    comps = list(nab) + [Phi]
    gen = torch.Generator().manual_seed(seed)
    dev, dt = device, torch.complex128

    def commutant_dim(oneforms, extra=None):
        Yd = Yalg.to(dev, dt)
        G = torch.zeros(16 * len(Yalg), 16 * len(Yalg), dtype=dt, device=dev)
        for o in oneforms:                                                         # o: (5, 128, 128) components
            od = o.to(dev, dt)
            Yo = torch.einsum("fab,cbd->fcad", Yd, od)
            oY = torch.einsum("cab,fbd->fcad", od, Yd)
            for g in range(16):
                Cg = (torch.einsum("ec,fcad->efad", alpha[:, :, g].to(dev, dt), Yo)
                      - torch.einsum("ec,fcad->efad", beta[:, :, g].to(dev, dt), oY)).reshape(16 * len(Yalg), -1)
                G += Cg.conj() @ Cg.T
        if extra is not None:                                  # constraints [X, 1_V⊗Z] = Σ_e E_e⊗[Y, Z]: block-diagonal in e
            for Z in extra:                                    # Z on M⊗F (128×128); C_Z: f ↦ [Y_f, Z] is (192 × 16384)
                Zd = Z.to(dev, dt)
                Cz = (Yd @ Zd - Zd @ Yd).reshape(len(Yalg), -1)
                Gz = Cz.conj() @ Cz.T
                for e in range(16):
                    sl = slice(e * len(Yalg), (e + 1) * len(Yalg))
                    G[sl, sl] += Gz
        w, V = torch.linalg.eigh(0.5 * (G + G.mH))
        k = int((w <= 1e-11 * w[-1]).sum())
        return k, w.cpu(), V[:, :k].cpu()

    def random_oneform():
        o = 0
        for _ in range(terms):
            a = A[int(torch.randint(len(A), (1,), generator=gen))]
            b = A[int(torch.randint(len(A), (1,), generator=gen))]
            c = float(torch.randn(1, generator=gen))
            o = o + c * torch.stack([a @ (Dc @ b - b @ Dc) for Dc in comps])
        return o
    ofs = [random_oneform() for _ in range(n_random)]
    k, w, Vn = commutant_dim(ofs)
    log(f"(b) dim W′ (algebra + {n_random} generic one-forms of D₀) = {k}   (eigenvalue gap: λ_k/λ_max {float(w[k] / w[-1]) if k < len(w) else float('nan'):.1e})")
    # (b′) the necessary condition for G3-S on W: does H* commute with W′? W′ elements as full operators (k × 512², small)
    Xs = [sum(torch.kron(Ev[e], torch.einsum("f,fab->ab", Vn[e * len(Yalg):(e + 1) * len(Yalg), j].to(CT), Yalg)) for e in range(16))
          for j in range(k)]
    Xs = [X / X.norm() for X in Xs]
    scal = sum(float(abs(torch.trace(X)) ** 2 / (X.norm() ** 2 * X.shape[0])) for X in Xs)
    log(f"(b′) W′ contains the scalars to weight {scal:.3f} (1 = exactly one scalar direction)")
    for ts in TEACHER_SEEDS:
        D = prod.dirac(torch.as_tensor(cfg[ts]))
        H = D @ D
        c = [float((H @ X - X @ H).norm() / H.norm()) for X in Xs]
        C = torch.stack([(H @ X - X @ H).reshape(-1) for X in Xs], 1)
        r = int((torch.linalg.svdvals(C) > 1e-10 * H.norm()).sum())
        log(f"(b′) teacher {ts}: max ‖[H*, X]‖/‖H*‖ over W′ = {max(c):.3e}; rank of X ↦ [H*, X] on W′ = {r}/{k} "
            f"⇒ {'H* ∈ W″ (necessary condition holds)' if r == 0 else f'H* ∉ W″: {r} commutant directions see H*'}")
    # is W′ = span(1, 1⊗R(M_N)⊗1)? project the candidates
    out = {"dim_W_prime": k}
    # (c) bimodule window: add J-images of the algebra and of the same one-forms (as full-space operators)
    CB = torch.as_tensor(fuzzy.clifford_04()[2], dtype=CT)
    for g in gam:                                          # J_V Γ_c J_V⁻¹ = Γ_c, so J-images of one-forms keep the factored form
        assert float((CB @ g.conj() @ torch.linalg.inv(CB) - g).norm()) < 1e-12
    Jmf = lambda Z: P.U_MF @ Z.conj() @ P.U_MF.conj().T
    J_alg = [Jmf(a) for a in A[:24]]
    J_ofs = [torch.stack([Jmf(o[c]) for c in range(len(gam))]) for o in ofs[:3]]
    k2, w2, _ = commutant_dim(ofs + J_ofs, J_alg)
    log(f"(c) dim (W ∪ JWJ⁻¹)′ restricted to the algebra commutant (24 J-algebra + 3 J-one-form constraints) = {k2}")
    out["dim_bimodule_commutant"] = k2
    with open(RUNS / "g3s.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def bimodule_odd_onb(prod: Product, cfg, chunk=64, log=print):
    """Complex ONB of span_ℂ(W_bi^odd), W_bi = W_PS^× ∪ J W_PS^× J⁻¹ (D₀ = chain 900), as odd γ-blocks (n, 2, h, h) on the
    CPU, complex128. Memory: plain odd window 2.4 GB → complex ONB 1.2 GB (window freed) → J-images 1.2 GB →
    union ONB ≤ 2.4 GB; host peak ≈ 7–8 GB."""
    P = prod.P
    perm = torch.cat([prod.plus, prod.minus])
    Up = P.U[perm][:, perm]                                                  # J = U·conj, in the γ-ordered basis
    h = prod.half

    def to_full(bl):                                                         # odd blocks (n, 2, h, h) → full (n, 2h, 2h)
        n = len(bl)
        F = torch.zeros(n, 2 * h, 2 * h, dtype=bl.dtype)
        F[:, :h, h:], F[:, h:, :h] = bl[:, 0], bl[:, 1]
        return F

    def to_blocks(F):
        assert float(F[:, :h, :h].abs().max() + F[:, h:, h:].abs().max()) < 1e-10, "J-image not odd"
        return torch.stack([F[:, :h, h:], F[:, h:, :h]], 1)

    W = build_window(prod, "PS", cfg[D0_SEED])
    WO = W["WO"]
    del W
    O1 = complex_onb(WO)                                                     # complex ONB of span_ℂ(W^odd)
    del WO
    log(f"plain odd window: complex dim {len(O1)}")
    JO = []
    for c in range(0, len(O1), chunk):                                       # J w J⁻¹ = U conj(w) Uᴴ, chunked (≈ 270 MB/chunk)
        F = to_full(O1[c:c + chunk])
        JO.append(to_blocks(Up @ F.conj() @ Up.conj().T))
    JO = torch.cat(JO)
    # union ONB without concatenating: both pieces are orthonormal, so the Gram is [[I, C], [Cᴴ, I]] with C = ⟨O1, JO⟩
    n1, n2 = len(O1), len(JO)
    f1, f2 = O1.reshape(n1, -1), JO.reshape(n2, -1)
    C = f1.conj() @ f2.T                                                      # (n1, n2), 5 MB
    G = torch.eye(n1 + n2, dtype=C.dtype)
    G[:n1, n1:], G[n1:, :n1] = C, C.mH
    w, V = torch.linalg.eigh(G)
    keep = w > 1e-10 * w.max()
    A = V[:, keep] / w[keep].sqrt()                                           # (n1+n2, k)
    Ob = (A[:n1].T @ f1 + A[n1:].T @ f2).reshape(-1, *O1.shape[1:])
    log(f"union Gram: overlap ‖C‖_op = {float(torch.linalg.matrix_norm(C, 2)):.3f} (1 = the J-images share a direction with W)")
    del O1, JO, f1, f2
    log(f"bimodule odd window: complex dim {len(Ob)}")
    return Ob


def g3s_span_check(device="cuda", chunk=64):
    """G3-S sufficient condition. If D₀ and every configuration direction B_k lie in span_ℂ(W_bi^odd), with
    W_bi = W_PS^× ∪ J W_PS^× J⁻¹, then every H(q) = D(q)² lies in span(W_bi·W_bi), so the two-point data ω(ab), a, b ∈ W_bi,
    determine ω on the whole H-family. Memory (complex128, γ-blocks 2×256²): plain odd window 2.4 GB
    → complex ONB 1.2 GB (window freed) → J-images 1.2 GB → union ONB ≤ 2.4 GB; targets 0.56 GB; host peak ≈ 7–8 GB,
    GPU < 6 GB."""
    log = _log(RUNS / "g3s_span.log")
    prod = Product()
    cfg = configs(prod)
    Ob = bimodule_odd_onb(prod, cfg, chunk, log)
    Obd = Ob.reshape(len(Ob), -1).to(device)
    targets = {"D0": torch.stack([prod.X0, prod.X0.mH])}
    for k in range(prod.dim):
        targets[f"B{k}"] = torch.stack([prod.B[k], prod.B[k].mH])
    names = list(targets)
    res = {}
    for c in range(0, len(names), chunk):
        T = torch.stack([targets[n] for n in names[c:c + chunk]]).reshape(len(names[c:c + chunk]), -1).to(device)
        coef = T @ Obd.conj().T                                              # ⟨o_j, t⟩ (complex ONB)
        R = T - coef @ Obd
        for n, r, t in zip(names[c:c + chunk], R.norm(dim=1), T.norm(dim=1)):
            res[n] = float(r / t)
    x_res = [res[f"B{k}"] for k in range(prod.nX)]
    y_res = [res[f"B{k}"] for k in range(prod.nX, prod.dim)]
    log(f"relative residual of D₀ in span_ℂ(W_bi^odd): {res['D0']:.2e}")
    log(f"configuration directions: x (gauge/base, {len(x_res)}) max {max(x_res):.2e}; y (Higgs, {len(y_res)}) max {max(y_res):.2e}")
    # if D₀ fails, split it into the Majorana block T and the rest
    K = Klein(prod)
    for name, op in (("T (Majorana)", K.T), ("D₀ − T", prod.dirac(torch.zeros(prod.dim, dtype=R64)) - K.T)):
        Xb = op[prod.plus][:, prod.minus]
        t = torch.stack([Xb, Xb.mH]).reshape(1, -1).to(device)
        r = t - (t @ Obd.conj().T) @ Obd
        res[name] = float(r.norm() / t.norm())
        log(f"relative residual of {name}: {res[name]:.2e}")
    ok = res["D0"] < 1e-10 and max(x_res + y_res) < 1e-10
    log(f"VERDICT: D(q) ∈ span_ℂ(W_bi) for all q: {ok}  ⇒  H-family ⊂ span(W_bi·W_bi) {'(sufficient condition holds)' if ok else 'NOT established by this test'}")
    with open(RUNS / "g3s_span.json", "w") as fh:
        json.dump({"residuals": res, "dim_plain_odd": None, "verdict": ok}, fh, indent=1, default=float)


# ---------------------------------------------------------------------------------------------------- the G3-S run
PRACTICE_SEED = 901                     # calibration teacher: independent of 101–103 (fixed in advance)
G3S_REFINE = ((0.02, 6000), (2e-3, 2000), (2e-4, 2000))
G3S_ITERS = (300, 700)                  # (n64, n128): plateau onsets on the practice teacher (g3s_calibrate)


@torch.no_grad()
def window_two_point(Obd, ObT, tau, chunk=128):
    """The student's data Ω_ij = ω(o_i o_j) on the bimodule ONB: for o = [[0, a], [b, 0]], o_i o_j = diag(a_i b_j, b_i a_j),
    so Ω_ij = Tr τ₊ a_i b_j + Tr τ₋ b_i a_j = vec(τ₊ a_i)·vec(b_jᵀ) + vec(τ₋ b_i)·vec(a_jᵀ). ObT = (vec aᵀ, vec bᵀ) rows."""
    n = len(Obd)
    t0, t1 = (t.to(Obd.device, Obd.dtype) for t in tau)
    aT, bT = ObT
    Om = torch.empty(n, n, dtype=Obd.dtype)
    for c in range(0, n, chunk):
        Pa = (t0 @ Obd[c:c + chunk, 0]).reshape(-1, aT.shape[1])
        Pb = (t1 @ Obd[c:c + chunk, 1]).reshape(-1, aT.shape[1])
        Om[c:c + chunk] = (Pa @ bT.T + Pb @ aT.T).cpu()
    return Om


@torch.no_grad()
def config_coeffs(prod: Product, Obd):
    """C_ki = ⟨o_i, B̃_k⟩ for B̃ ∈ {D₀, B̃_1, …, B̃_268} (odd blocks (X, Xᴴ)): the model's own directions in the window ONB."""
    T = torch.cat([torch.stack([prod.X0, prod.X0.mH])[None], torch.stack([prod.B, prod.B.mH], 1)]).to(Obd.device, Obd.dtype)
    Tf, Of = T.reshape(len(T), -1), Obd.reshape(len(Obd), -1)
    C = Tf @ Of.conj().T
    res = float(((Tf - C @ Of).norm(dim=1) / Tf.norm(dim=1)).max())
    return C.cpu(), res


@torch.no_grad()
def direct_moments(prod: Product, tau, device):
    """Used only in check C1: Tr(τ B̃_k B̃_l) = Tr τ₊ B_k B_lᴴ + Tr τ₋ B_kᴴ B_l, read from τ itself."""
    B = torch.cat([prod.X0[None], prod.B]).to(device)
    Bf = B.reshape(len(B), -1).conj()
    t0, t1 = (t.to(device) for t in tau)
    m = (t0 @ B).reshape(len(B), -1) @ Bf.T                                   # [k, l] = vec(τ₊ B_k)·conj vec(B_l)
    m = m + ((B @ t1).reshape(len(B), -1) @ Bf.T).T                           # [l, k] = vec(B_l τ₋)·conj vec(B_k)
    return m.cpu()


def moment_data(m):
    """(ω(D₀²), a_k = ω({D₀, B̃_k}), M_kl = ½ω({B̃_k, B̃_l})) from m_kl = ω(B̃_k B̃_l), real parts; and the imaginary
    part of the symmetrised moments relative to their size (C1: a state's ω({A, B}) is real for Hermitian A, B)."""
    ms = 0.5 * (m + m.T)
    imag = float(ms.imag.abs().max() / ms.abs().max())
    ms = ms.real.to(R64)
    return (float(ms[0, 0]), 2 * ms[0, 1:], ms[1:, 1:]), imag


def lifted_H(X0, B, th, Th):
    """H(θ, Θ) = D₀² + Σ θ_k {D₀, B̃_k} + Σ Θ_kl B̃_k B̃_l in γ-blocks, Θ real symmetric; equals H(q) at (q, qqᵀ)."""
    Bt = torch.einsum("k,kij->ij", th.to(B.dtype), B)
    Y = torch.einsum("kl,lij->kij", Th.to(B.dtype), B)                        # Y_k = Σ_l Θ_kl B_l
    Hp = X0 @ X0.mH + Bt @ X0.mH + X0 @ Bt.mH + torch.einsum("kij,kmj->im", B, Y.conj())
    Hm = X0.mH @ X0 + Bt.mH @ X0 + X0.mH @ Bt + torch.einsum("kji,kjm->im", B.conj(), Y)
    return 0.5 * (Hp + Hp.mH), 0.5 * (Hm + Hm.mH)


def free_energy(X0, B, th, S, beta, mom):
    """F = log Tr e^{−βH(θ,Θ)} + β ω(H(θ,Θ)), Θ = (S + Sᵀ)/2. Convex; F ≥ S(ω) with equality iff Gibbs(H) = ω."""
    w0, a, M = mom
    Th = 0.5 * (S + S.T)
    lam = torch.cat([torch.linalg.eigvalsh(H) for H in lifted_H(X0, B, th, Th)])
    return torch.logsumexp(-beta * lam, 0) + beta * (w0 + th @ a + (Th * M).sum())


def h_err(prod: Product, Hb, Hs):
    """min_c ‖H − H* − c·1‖ / ‖H*‖ over both γ-blocks (H is identified only up to a constant)."""
    D = [a.to(torch.complex128).cpu() - b.cpu() for a, b in zip(Hb, Hs)]
    c = sum(torch.diagonal(d).sum() for d in D) / (2 * prod.half)
    num = sum(float((d - c * torch.eye(prod.half, dtype=d.dtype)).norm()) ** 2 for d in D)
    return math.sqrt(num / sum(float(h.norm()) ** 2 for h in Hs))


def convex_step(prod: Product, mom, beta, device, iters, log, Hs=None, every=25, time_cap=None):
    """G3-S convex step from θ = 0, Θ = 0 (H = D₀²): L-BFGS (strong Wolfe, history 50), complex64 then complex128.
    iters = (n64, n128). Hs (the teacher's H*) is used only for the logged score, not by the optimiser."""
    th, S = torch.zeros(prod.dim, dtype=R64), torch.zeros(prod.dim, prod.dim, dtype=R64)
    t_start, trace = time.time(), []
    for (ct, rt), n_it in zip(((torch.complex64, torch.float32), (torch.complex128, torch.float64)), iters):
        X0, B = prod.X0.to(device, ct), prod.B.to(device, ct)
        md = (mom[0], mom[1].to(device, rt), mom[2].to(device, rt))
        thp, Sp = th.to(device, rt).requires_grad_(True), S.to(device, rt).requires_grad_(True)
        opt = torch.optim.LBFGS([thp, Sp], lr=1, max_iter=every, history_size=50, line_search_fn="strong_wolfe",
                                tolerance_grad=0.0, tolerance_change=0.0)

        def closure():
            opt.zero_grad()
            F = free_energy(X0, B, thp, Sp, beta, md)
            F.backward()
            return F

        done = 0
        while done < n_it:
            F = float(opt.step(closure).detach())
            done += every
            g = math.sqrt(float(thp.grad.norm()) ** 2 + float(Sp.grad.norm()) ** 2) / beta
            rec = {"prec": str(ct).split(".")[-1], "it": done, "F": F, "mismatch": g / math.sqrt(float(md[1].norm()) ** 2 + float(md[2].norm()) ** 2),
                   "t": time.time() - t_start}
            if Hs is not None:
                with torch.no_grad():
                    rec["H_err"] = h_err(prod, lifted_H(prod.X0.to(device, torch.complex128), prod.B.to(device, torch.complex128),
                                                        thp.detach().double(), 0.5 * (Sp.detach() + Sp.detach().T).double()), Hs)
            trace.append(rec)
            log("   " + "  ".join(f"{k} {v:.3e}" if isinstance(v, float) else f"{k} {v}" for k, v in rec.items()))
            if time_cap is not None and time.time() - t_start > time_cap:
                log(f"   time cap {time_cap:.0f} s reached")
                break
        th, S = thp.detach().to("cpu", R64), Sp.detach().to("cpu", R64)
    Th = 0.5 * (S + S.T)
    with torch.no_grad():
        Hb = lifted_H(prod.X0.to(device, torch.complex128), prod.B.to(device, torch.complex128), th.to(device), Th.to(device))
    return th, Th, tuple(h.cpu() for h in Hb), trace


def full_from_blocks(prod: Product, Hb):
    n = 2 * prod.half
    F = torch.zeros(n, n, dtype=Hb[0].dtype)
    p, m = prod.plus, prod.minus
    F[p[:, None], p[None, :]] = Hb[0]
    F[m[:, None], m[None, :]] = Hb[1]
    return F


def refine_mod_const(prod: Product, q0, Hhat, device, schedule=G3S_REFINE):
    """Factorisation refinement against Ĥ with the constant removed in closed form; Adam with a fixed lr decay."""
    B, X0 = prod.B.to(device, torch.complex128), prod.X0.to(device, torch.complex128)
    Hs = [h.to(device, torch.complex128) for h in Hhat]
    Hn2 = sum(float(h.norm()) ** 2 for h in Hs)
    I = torch.eye(prod.half, dtype=torch.complex128, device=device)
    q = q0.clone().to(device).requires_grad_(True)
    opt = torch.optim.Adam([q], lr=schedule[0][0], eps=1e-30)
    for lr, steps in schedule:
        for g in opt.param_groups:
            g["lr"] = lr
        for _ in range(steps):
            D = [a - b for a, b in zip(H_blocks(prod.X(q, B, X0)), Hs)]
            c = sum(torch.diagonal(d).sum() for d in D) / (2 * prod.half)
            L = sum(((d - c * I).abs() ** 2).sum() for d in D) / Hn2
            opt.zero_grad()
            L.backward()
            opt.step()
    return q.detach().cpu(), math.sqrt(float(L.detach()))


def g3s_prepare(device, log):
    """Window ONB (once), moved to the GPU with its transposed rows; the model's coefficients C in it."""
    prod = Product()
    cfg = configs(prod)
    Ob = bimodule_odd_onb(prod, cfg, log=log)
    Obd = Ob.to(device)
    del Ob
    ObT = tuple(Obd[:, k].transpose(-1, -2).reshape(len(Obd), -1).contiguous() for k in (0, 1))
    C, res = config_coeffs(prod, Obd)
    log(f"model directions in span_ℂ(W_bi^odd): max relative residual {res:.2e} (g3s_span: ≤ 3e-14)")
    return prod, cfg, Obd, ObT, C


def g3s_teacher(prod, K, Obd, ObT, C, q_star, device, iters, log, seeds=(0, 1, 2), time_cap=None, keep=False):
    """One teacher through the G3-S pipeline: data → C1 → C2 → convex step → initialiser → refinement."""
    T = teacher_data(prod, q_star)
    beta, Hs = T["beta"], T["H"]
    Om = window_two_point(Obd, ObT, T["tau"])
    m = C @ Om @ C.T
    md = direct_moments(prod, T["tau"], device)                                  # check only
    c1_dev = float((m - md).abs().max() / md.abs().max())
    mom, c1_imag = moment_data(m)
    log(f"C1: window-route moments vs direct: max rel dev {c1_dev:.2e}; Im of symmetrised moments {c1_imag:.2e}  (≤ 1e-10)")
    q = T["q"]
    X0d, Bd = prod.X0.to(device), prod.B.to(device)
    with torch.no_grad():
        Hl = lifted_H(X0d, Bd, q.to(device), torch.outer(q, q).to(device))
    c2_lift = math.sqrt(sum(float((a.cpu() - b).norm()) ** 2 for a, b in zip(Hl, Hs)) / sum(float(h.norm()) ** 2 for h in Hs))
    th, S = q.clone().to(device).requires_grad_(True), torch.outer(q, q).to(device).requires_grad_(True)
    free_energy(X0d, Bd, th, S, beta, (mom[0], mom[1].to(device), mom[2].to(device))).backward()
    c2_grad = math.sqrt(float(th.grad.norm()) ** 2 + float(S.grad.norm()) ** 2) / beta / math.sqrt(float(mom[1].norm()) ** 2 + float(mom[2].norm()) ** 2)
    log(f"C2: lifted H at (q*, q*q*ᵀ) vs H(q*) {c2_lift:.2e} (≤ 1e-12); moment mismatch at the truth {c2_grad:.2e} (≤ 1e-10)")
    out = {"beta": beta, "C1": {"dev": c1_dev, "imag": c1_imag}, "C2": {"lift": c2_lift, "mismatch": c2_grad}}
    th, Th, Hhat, trace = convex_step(prod, mom, beta, device, iters, log, Hs=Hs, time_cap=time_cap)
    out["convex"] = {"H_err": h_err(prod, Hhat, Hs), "trace": trace}
    log(f"P2 convex step: min_c ‖Ĥ − H* − c‖/‖H*‖ = {out['convex']['H_err']:.2e} (≤ 1e-4)")
    q0, info = isotypic_init(prod, K, T, H=full_from_blocks(prod, Hhat))
    out["init"] = info
    log(f"P3 initialiser on Ĥ: cos(x_init, x*) {info['cos_x']:+.3f} (> 0)   y-res {info['res_y']:.1e}  x-res {info['res_x']:.1e}  cos(y_ν, y*) {info['cos_y']:+.3f}")
    Dstar = prod.dirac(q)
    images = {g: (q if g == "e" else K.act(g, q)) for g in ("e", "sx", "sy", "s")}
    out["runs"] = {}
    for sd in seeds:
        qs = q0 + 1e-3 * torch.randn(prod.dim, generator=torch.Generator().manual_seed(sd), dtype=R64)
        qh, L = refine_mod_const(prod, qs, Hhat, device)
        De = prod.dirac(qh)
        d = {g: float((De - prod.dirac(qg)).norm() / Dstar.norm()) for g, qg in images.items()}
        with torch.no_grad():                                                # P4′: normalised by the model's own ‖H(q̂)‖ (mod c)
            Hq = H_blocks(prod.X(qh))
            Dq = [a - b for a, b in zip(Hq, Hhat)]
            cq = sum(torch.diagonal(x).sum() for x in Dq) / (2 * prod.half)
            I = torch.eye(prod.half, dtype=Dq[0].dtype)
            Lm = math.sqrt(sum(float((x - cq * I).norm()) ** 2 for x in Dq) / sum(float(h.norm()) ** 2 for h in Hq))
        out["runs"][sd] = {"fact_res": L, "fact_res_model": Lm, "D_dist": d}
        log(f"   P4 seed {sd}: factorisation residual vs Ĥ {L:.2e} (P4′, by ‖H(q̂)‖: {Lm:.2e})   D-dist e {d['e']:.2e}  sx {d['sx']:.3f}  sy {d['sy']:.3f}  s {d['s']:.3f}")
        if keep:
            out.setdefault("_qhat", {})[sd] = qh
    if keep:
        out["_Hhat"] = Hhat
    return out


def g3s_calibrate(device="cuda", n64=4000, n128=1000, cap=900.0):
    """Calibration on the practice teacher (chain 901) only: convex step, budget-limited (15 GPU-minutes)."""
    log = _log(RUNS / "g3s_calib.log")
    prod, cfg, Obd, ObT, C = g3s_prepare(device, log)
    T = teacher_data(prod, cfg[PRACTICE_SEED])
    Om = window_two_point(Obd, ObT, T["tau"])
    m = C @ Om @ C.T
    md = direct_moments(prod, T["tau"], device)
    mom, imag = moment_data(m)
    log(f"practice teacher {PRACTICE_SEED}: β {T['beta']:.4f}; C1 dev {float((m - md).abs().max() / md.abs().max()):.2e}, imag {imag:.2e}")
    th, Th, Hhat, trace = convex_step(prod, mom, T["beta"], device, (n64, n128), log, Hs=T["H"], time_cap=cap)
    log(f"calibration: final H err {h_err(prod, Hhat, T['H']):.2e} after {trace[-1]['t']:.0f} s")
    with open(RUNS / "g3s_calib.json", "w") as fh:
        json.dump(trace, fh, indent=1, default=float)


def g3s_diagnose(device="cuda", teacher=102):
    """Post-hoc: why P4's residual vs Ĥ is 1.7–2× Ĥ's H err.
    Re-runs one teacher with seed 0, keeps Ĥ and q̂, and decomposes the residual by normalisation and by convergence."""
    log = _log(RUNS / "g3s_diag.log")
    prod, cfg, Obd, ObT, C = g3s_prepare(device, log)
    K = Klein(prod)
    log(f"teacher {teacher} (re-run, seed 0)")
    out = g3s_teacher(prod, K, Obd, ObT, C, cfg[teacher], device, G3S_ITERS, log, seeds=(0,), keep=True)
    T = teacher_data(prod, cfg[teacher])
    Hs, Hhat, qh, qs = T["H"], out.pop("_Hhat"), out.pop("_qhat")[0], T["q"]
    n = 2 * prod.half
    I = torch.eye(prod.half, dtype=torch.complex128)
    fro = lambda Hb: math.sqrt(sum(float(h.norm()) ** 2 for h in Hb))
    centred = lambda Hb: fro([h - (sum(torch.diagonal(g).sum() for g in Hb) / n) * I for h in Hb])
    c = float((sum(torch.diagonal(a - b).sum() for a, b in zip(Hhat, Hs)) / n).real)

    def resid(q):
        D = [a - b for a, b in zip(H_blocks(prod.X(q)), Hhat)]
        cq = sum(torch.diagonal(d).sum() for d in D) / n
        return fro([d - cq * I for d in D])

    r = {"c": c, "mean_eig_Hstar": float((sum(torch.diagonal(h).sum() for h in Hs) / n).real),
         "norm_Hhat/norm_Hstar": fro(Hhat) / fro(Hs), "centred_Hhat/norm_Hstar": centred(Hhat) / fro(Hs),
         "H_err": h_err(prod, Hhat, Hs)}
    for name, q in (("q*", qs), ("q̂", qh)):
        r[f"res({name})/‖Ĥ‖"], r[f"res({name})/‖H*‖"] = resid(q) / fro(Hhat), resid(q) / fro(Hs)
    q2, _ = refine_mod_const(prod, qh, Hhat, device, schedule=((2e-4, 2000), (2e-5, 2000)))
    r["res(q̂ + 4000 steps)/‖H*‖"] = resid(q2) / fro(Hs)
    r["D-dist(q̂ + 4000 steps)"] = float((prod.dirac(q2) - prod.dirac(qs)).norm() / prod.dirac(qs).norm())
    for k, v in r.items():
        log(f"   {k}: {v:.4e}")
    out["diag"] = r
    with open(RUNS / "g3s_diag.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


def g3s_run(device="cuda", tag="g3s_run"):
    """Scored run (teachers 101–103) with the budget fixed by calibration (G3S_ITERS). tag "g3s_run2" = the P4′
    rerun (corrected scoring, fixed before the rerun); it also saves Ĥ and q̂."""
    assert G3S_ITERS is not None, "G3S_ITERS is set only from the practice-teacher calibration (pre-registered)"
    log = _log(RUNS / f"{tag}.log")
    prod, cfg, Obd, ObT, C = g3s_prepare(device, log)
    K = Klein(prod)
    out, saved = {}, {}
    for ts in TEACHER_SEEDS:
        log(f"teacher {ts}")
        out[ts] = g3s_teacher(prod, K, Obd, ObT, C, cfg[ts], device, G3S_ITERS, log, keep=True)
        Hh, qh = out[ts].pop("_Hhat"), out[ts].pop("_qhat")
        saved[f"Hhat_p_{ts}"], saved[f"Hhat_m_{ts}"] = Hh[0].numpy(), Hh[1].numpy()
        saved.update({f"qhat_{ts}_{sd}": v.numpy() for sd, v in qh.items()})
        np.savez(RUNS / f"{tag}_arrays.npz", **saved)
        with open(RUNS / f"{tag}.json", "w") as fh:
            json.dump(out, fh, indent=1, default=float)
    p1 = all(v["C1"]["dev"] <= 1e-10 and v["C1"]["imag"] <= 1e-10 and v["C2"]["lift"] <= 1e-12 and v["C2"]["mismatch"] <= 1e-10 for v in out.values())
    p2 = all(v["convex"]["H_err"] <= 1e-4 for v in out.values())
    p3 = all(v["init"]["cos_x"] > 0 for v in out.values())
    n4 = sum(r["D_dist"]["e"] <= 1e-3 and r["fact_res"] <= 1e-4 for v in out.values() for r in v["runs"].values())
    n4p = sum(r["D_dist"]["e"] <= 1e-3 and r["fact_res_model"] <= 1e-4 for v in out.values() for r in v["runs"].values())
    log(f"G3-S verdict: P1 {p1}  P2 {p2}  P3 {p3}  P4 (as first registered) {n4}/9  P4′ {n4p}/9")


def path_diagnostics(device="cuda", s_values=(0.1, 0.271, 0.4095, 0.5217, 0.6513, 0.8147, 1.0), stuck=("102/0", "103/2")):
    """Diagnosis of the G3 stuck runs (existing objects only; no training):
    (a) stage-s loss along the segment from each stuck endpoint to its teacher (where does the barrier appear?);
    (b) conditioning of the stage-s KMS linearisation at each teacher, and the share of each stuck displacement that
        lies in the weakest 10% of right-singular directions (random baseline 0.10)."""
    log = _log(RUNS / "pathdiag.log")
    prod = Product()
    cfg = configs(prod)
    W = build_window(prod, "PS", cfg[D0_SEED])
    out = {"segments": {}, "conditioning": {}}
    # (a) segment profiles, complex64 (losses here are ≥ 1e-14, far above the float32 floor ~1e-21)
    Wd = on_device(W, device, torch.complex64)
    B, X0 = prod.B.to(device, torch.complex64), prod.X0.to(device, torch.complex64)
    ts_grid = torch.linspace(0, 1, 21, dtype=R64)
    for key in stuck:
        ts = int(key.split("/")[0])
        T = teacher_data(prod, cfg[ts])
        qs = torch.as_tensor(np.load(RUNS / f"q_{key.replace('/', '_')}.npy"))
        path = dict(data_path(T["tau"]))
        prof = {}
        with torch.no_grad():
            for sv in s_values:
                s_key = min(path, key=lambda x: abs(x - sv))
                tau = [t.to(device, torch.complex64) for t in path[s_key]]
                prof[s_key] = [float(kms_loss(prod.X((qs + t * (T["q"] - qs)).to(device, torch.float32), B, X0), tau,
                                              s_key * T["beta"], Wd) / s_key ** 2) for t in ts_grid]
        out["segments"][key] = prof
        for s_key, L in prof.items():
            i_max = int(np.argmax(L))
            log(f"(a) {key} s {s_key:.4f}: L(stuck) {L[0]:.2e}  max {max(L):.2e} at t = {float(ts_grid[i_max]):.2f}  "
                f"L(t=0.5) {L[10]:.2e}  monotone to teacher: {all(L[i + 1] <= L[i] * (1 + 1e-6) for i in range(20))}")
    del Wd
    torch.cuda.empty_cache()
    # (b) conditioning along the path at the teachers (complex128 sketch, as in the checks)
    for ts in TEACHER_SEEDS:
        T = teacher_data(prod, cfg[ts])
        path = dict(data_path(T["tau"]))
        dqs = {k: torch.as_tensor(np.load(RUNS / f"q_{k.replace('/', '_')}.npy")) - T["q"] for k in stuck if k.startswith(str(ts))}
        S = sketch_elements(W, 30, 7000, device, torch.complex128)
        for sv in s_values:
            s_key = min(path, key=lambda x: abs(x - sv))
            Ts = dict(T, tau=path[s_key], beta=s_key * T["beta"])
            J = sketch_jacobian(prod, Ts, S, device)
            Jr = torch.cat([J.real, J.imag])
            _, sig, Vh = torch.linalg.svd(Jr, full_matrices=False)
            weak = Vh[-27:]
            share = {k: float((weak @ d).norm() ** 2 / d.norm() ** 2) for k, d in dqs.items()}
            out["conditioning"].setdefault(ts, {})[s_key] = {"cond": float(sig[-1] / sig[0]), "n_below_1e-3": int((sig < 1e-3 * sig[0]).sum()),
                                                             "weak_share": share}
            log(f"(b) teacher {ts} s {s_key:.4f}: σ_min/σ_max {float(sig[-1] / sig[0]):.2e}  #σ < 1e-3·σ_max: {int((sig < 1e-3 * sig[0]).sum())}"
                + "".join(f"   share of Δq({k}) in weakest 27: {v:.3f}" for k, v in share.items()))
    with open(RUNS / "pathdiag.json", "w") as fh:
        json.dump(out, fh, indent=1, default=float)


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "checks"
    {"checks": checks, "train": train_all, "pathdiag": path_diagnostics, "train_g3b": train_g3b, "klein": klein_checks, "factorization": factorization_test, "g3f": g3f_test, "g3s": g3s_commutant_check, "g3s_span": g3s_span_check, "g3s_calib": g3s_calibrate, "g3s_run": g3s_run, "g3s_rerun": lambda: g3s_run(tag="g3s_run2"), "g3s_diag": g3s_diagnose}[cmd]()
