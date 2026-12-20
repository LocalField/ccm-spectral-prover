"""The exact admissible Dirac space, the doubled grading, and the algebra action (the KMS window).

SPACE "ccm" (default since 2026-10-03, build plan §2e / §10b): D(Y) ≅ ℝ¹⁰, the Dirac operators that
satisfy the FULL CCM condition set (self-adjoint, ℂ-linear, odd for Γm, JD = DJ, [D, π(ℂ_F)] = 0,
order-one for CCM's π = (L w, L c), π° = (R c, R w)). Computed exactly by
`Formalization/computations/ncg_ccm_dirac_space.py`, stored as 10 FULL 64×64 operators, already in
Yukawa coordinates: θ = (Y_ν, Y_u, Y_e, Y_d, Y_R), two real directions each. The window is CCM's
π(A_F) (24 ops). The tree's CC-double window is not inside span(π ∪ π°), so it is kept only for comparison.

SPACES "mixed" / "shipped" (the T-only block spaces below) are WRONG for the SM (§2e) and are kept for
regression and comparison only.

Authority runs Formalization → here. Each space is frozen to `admissible_basis_<space>.npz` with a
SHA-256 so the model never re-derives it, and a test regenerates it and compares.

Lean referents (Compatibility/Compatibility/NCG/):
  - HFBlock = M₄(ℂ) as a real 32-dim space; HFGen = HFBlock × HFBlock (64 real dims)
  - gammaMixGen = prodEnd gammaF (R_op (−χ)) = Γm             (DoubledKO.lean §5)
  - diracCCM, IsOrderOneCCM, bimodLCCM / bimodRCCM = π / π°    (CCMDirac.lean; one point of D(Y))
  - swapJ (x, y) ↦ (yᴴ, xᴴ)                                    (Doubling.lean)

Block spaces ("mixed" 76, "shipped" 48; ncg_form_signature.py): blocks B with the tree's twisted
order-one, D = mk4 0 B Bᵀ 0. The blocks are NOT Dirac operators, B is never symmetric, and B² is not a
Hamiltonian (§2a). "shipped" uses gammaGen = (L_χ, −L_χ), which fails evenness for the CC double (§2d).
"""
import contextlib
import hashlib
import io
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
COMPUTATIONS = HERE.parents[1] / "computations"          # ccm-spectral-prover layout (was Formalization/computations)
SPACES = ("ccm", "mixed", "shipped")
GRADINGS = ("mixed", "shipped")                            # the T-only block spaces (regression only)
WINDOWS = ("pi", "bimodule", "tree")


def cache_path(space: str) -> Path:
    return HERE / f"admissible_basis_{space}.npz"


def _sha(blocks: np.ndarray) -> str:
    return hashlib.sha256(np.ascontiguousarray(blocks, dtype=np.int64).tobytes()).hexdigest()


def _frozen(data: dict) -> np.ndarray:
    """The array the SHA is recorded for: full operators ("ccm") or off-diagonal blocks."""
    return data["operators"] if "operators" in data else data["blocks"]


def space_of(data: dict) -> str:
    return str(data["space"]) if "space" in data else str(data["grading"])


def build_ccm() -> dict:
    """D(Y): the 10 full operators under the full CCM conditions (slow: ~30 s). §2e, §10b."""
    sys.path.insert(0, str(COMPUTATIONS))
    with contextlib.redirect_stdout(io.StringIO()):
        import ncg_ccm_dirac_space as CC
        import ncg_lepton_block_audit as AU
    from ncg_twist_codimension import weak_gens, colour_gens, Lam, Rho
    K = AU.K
    A = AU.lift_all(CC.ccm_A_basis())                      # 8 Yukawa directions (copy-2 block = C A C)
    B = AU.lift_all(AU.ccm_T_basis(with_J=True))           # 2 Majorana directions ν_R ↔ ν̄_R
    Z = np.zeros((32, 32))
    ops = np.stack([CC.full_D(a, Z) for a in A] + [CC.full_D(Z, b) for b in B])
    diag = lambda P1, P2: np.block([[P1, Z], [Z, P2]])
    alg = AU.ccm_algebra()
    cf = []
    for lam in ((1, 0), (0, 1)):                           # ℂ_F = (λ, λ, 0), λ ∈ {1, i}
        Lw, _, Lc_, _ = AU.lam_mats(lam)
        cf.append(diag(Lw, Lc_))
    return {
        "space": np.array("ccm"),
        "grading": np.array("mixed"),                      # Γm = CCM's γ_F (§2e, 0/32 mismatches)
        "operators": np.rint(ops).astype(np.int64),
        "n_yukawa": np.array(len(A)),
        "gamma_L": K.Lc.astype(np.int64),
        "gamma_R": K.Rc.astype(np.int64),
        "conj": np.rint(K.C).astype(np.int64),
        "pi": np.stack([diag(P1, P2) for P1, P2, _, _ in alg]).astype(np.int64),
        "pi_opp": np.stack([diag(Q1, Q2) for _, _, Q1, Q2 in alg]).astype(np.int64),
        "cf": np.stack(cf).astype(np.int64),
        "weak_L": np.stack([Lam(m) for m in weak_gens]).astype(np.int64),
        "weak_R": np.stack([Rho(m) for m in weak_gens]).astype(np.int64),
        "colour_L": np.stack([Lam(m) for m in colour_gens]).astype(np.int64),
        "colour_R": np.stack([Rho(m) for m in colour_gens]).astype(np.int64),
        "sha256": np.array(_sha(np.rint(ops))),
    }


def build_from_formalization(grading: str = "mixed") -> dict:
    """Recompute the exact basis from the Formalization scripts (slow: ~20 s)."""
    if grading not in GRADINGS:
        raise ValueError(f"grading must be one of {GRADINGS}, got {grading!r}")
    sys.path.insert(0, str(COMPUTATIONS))
    with contextlib.redirect_stdout(io.StringIO()):
        import ncg_form_signature as F                     # runs the exact signature computation
    from ncg_twist_codimension import BASIS, cmul, nullspace, weak_gens, colour_gens, Lam, Rho
    from ncg_dirac_intersect import P, chirality, dagger

    gL, gR = Lam(chirality()).astype(np.int64), Rho(chirality()).astype(np.int64)
    # Oddness of D = mk4 0 B Bᵀ 0 against (P, Q) is  P·B + B·Q = 0  (P, Q symmetric).
    #   shipped  (L_χ, −L_χ):  L·B − B·L   (the commutator of isOddGen_offDiag_iff)
    #   mixed    (L_χ, −R_χ):  L·B − B·R
    Q = gL if grading == "shipped" else gR
    odd = F.opmatrix_from_fn(lambda X: gL @ X - X @ Q, P)
    ns = nullspace(np.concatenate([F.C12 % P, F.TC21 % P, F.M_sa % P, odd % P], axis=1).T % P, P)
    blocks = np.stack([F.lift(ns[t], P).reshape(F.DIM, F.DIM) for t in range(ns.shape[0])])

    def coords(M):                                         # real coordinates in BASIS (Gram = I)
        return [sum(cmul(dagger(b), M)[i, i, 0] for i in range(4)) for b in BASIS]
    conj = np.stack([coords(dagger(b)) for b in BASIS], axis=1)  # x ↦ xᴴ, so swapJ = [[0,C],[C,0]]
    return {
        "grading": np.array(grading),
        "blocks": blocks.astype(np.int64),
        "gamma_L": gL,
        "gamma_R": gR,
        "conj": np.rint(conj).astype(np.int64),
        "weak_L": np.stack([Lam(m) for m in weak_gens]).astype(np.int64),
        "weak_R": np.stack([Rho(m) for m in weak_gens]).astype(np.int64),
        "colour_L": np.stack([Lam(m) for m in colour_gens]).astype(np.int64),
        "colour_R": np.stack([Rho(m) for m in colour_gens]).astype(np.int64),
        "sha256": np.array(_sha(blocks)),
    }


def load(space: str = "ccm", rebuild: bool = False) -> dict:
    """The frozen basis for a space. Builds and caches it on first use."""
    if space not in SPACES:
        raise ValueError(f"space must be one of {SPACES}, got {space!r}")
    path = cache_path(space)
    if rebuild or not path.exists():
        data = build_ccm() if space == "ccm" else build_from_formalization(space)
        np.savez_compressed(path, **data)
    with np.load(path) as z:
        data = {k: z[k] for k in z.files}
    if _sha(_frozen(data)) != str(data["sha256"]):
        raise RuntimeError(f"{path.name}: basis does not match its recorded SHA-256")
    return data


def dirac_basis(data: dict) -> np.ndarray:
    """The admissible space as full 64×64 operators: D(θ) = Σ θᵢ Dᵢ."""
    if "operators" in data:
        return data["operators"].astype(float)
    E = data["blocks"].astype(float)
    Z = np.zeros_like(E[0])
    return np.stack([np.block([[Z, e], [e.T, Z]]) for e in E])


def grading_matrix(data: dict) -> np.ndarray:
    """The 64×64 grading on HFGen: Γm = diag(L_χ, −R_χ) (mixed) or gammaGen = diag(L_χ, −L_χ)."""
    gL, gR = data["gamma_L"], data["gamma_R"]
    z = np.zeros_like(gL)
    second = -gR if str(data["grading"]) == "mixed" else -gL
    return np.block([[gL, z], [z, second]])


def swapJ_matrix(data: dict) -> np.ndarray:
    """Lean's swapJ (x, y) ↦ (yᴴ, xᴴ) as a 64×64 matrix (Doubling.lean:196)."""
    C = data["conj"]
    z = np.zeros_like(C)
    return np.block([[z, C], [C, z]])


def window_operators(data: dict, kind: str | None = None) -> np.ndarray:
    """The KMS window W. Default: CCM's π(A_F) for "ccm", the tree's CC double for the block spaces.

    "pi"       π(a) = diag(L w(a), L c(a)), a over a real basis of ℂ ⊕ ℍ ⊕ M₃(ℂ) (24 ops)
    "bimodule" π(A_F) ∪ π°(A_F), π°(b) = diag(R c(b), R w(b)) = Jπ(b*)J⁻¹ (48 ops, span 47)
    "tree"     weak gens as bimodLOpp diag(L w, R w), colour gens mirror-image diag(R c, L c) (26 ops).
               ℂ acts independently on the weak and colour indices, so this is NOT inside
               span(π ∪ π°) (§10b).
    """
    kind = kind or ("pi" if "pi" in data else "tree")
    if kind not in WINDOWS:
        raise ValueError(f"window must be one of {WINDOWS}, got {kind!r}")
    if kind == "pi":
        return data["pi"]
    if kind == "bimodule":
        return np.concatenate([data["pi"], data["pi_opp"]])
    z = np.zeros_like(data["weak_L"][0])
    weak = [np.block([[L, z], [z, R]]) for L, R in zip(data["weak_L"], data["weak_R"])]
    colour = [np.block([[R, z], [z, L]]) for L, R in zip(data["colour_L"], data["colour_R"])]
    return np.stack(weak + colour)


def pati_salam_action() -> np.ndarray:
    """π_PS(A_PS), A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ) (§10e): (L blockdiag(q_L, q_R), L m) on (copy 1, copy 2).
    40 real generators. It contains π_CCM via ℍ_R ∋ diag(λ, λ̄) = re λ + (im λ)·qI and
    M₄ ∋ blockdiag(λ, m₃). The lepton is the fourth colour."""
    sys.path.insert(0, str(COMPUTATIONS))
    from ncg_twist_codimension import cz, q1, qI, qJ, qK, ONE, IMU, Lam
    Z = np.zeros((32, 32), dtype=np.int64)

    def weak_ps(QL, QR):
        M = cz(4)
        M[0:2, 0:2], M[2:4, 2:4] = QL, QR
        return M
    quats = (q1, qI, qJ, qK)
    ops = ([np.block([[Lam(weak_ps(q, cz(2))), Z], [Z, Z]]) for q in quats]
           + [np.block([[Lam(weak_ps(cz(2), q)), Z], [Z, Z]]) for q in quats])
    for i in range(4):
        for j in range(4):
            for u in (ONE, IMU):
                m = cz(4)
                m[i, j] = u
                ops.append(np.block([[Z, Z], [Z, Lam(m)]]))
    return np.stack(ops)


def one_form_window(data: dict, D0: np.ndarray, tol: float = 1e-9, algebra: np.ndarray | None = None) -> np.ndarray:
    """W₁: a Frobenius-orthonormal basis of span(π(A) ∪ {a[D₀, b]}), for a FIXED reference D₀ (§10c).

    The one-forms are built from D₀, not the student's D, so the certificate is a fixed observable.
    With an orthonormal basis the ℓ² KMS loss depends only on the span (orthogonal-invariant).
    Default algebra: CCM's π(A_F) (dims 24 + 8 = 32 for generic D₀). §10e passes
    pati_salam_action() instead (no order-one is imposed on the one-forms).
    """
    pi = data["pi"].astype(float) if algebra is None else algebra.astype(float)
    ops = np.concatenate([pi, np.stack([a @ (D0 @ b - b @ D0) for a in pi for b in pi])])
    _, s, Vh = np.linalg.svd(np.stack([x.ravel() for x in ops]), full_matrices=False)
    return Vh[s > tol * s[0]].reshape(-1, *D0.shape)


def plain_swap_pairing(ops: np.ndarray) -> np.ndarray:
    """G[i,j] = ½ tr(J₀ Dᵢ J₀ Dⱼ), J₀ (x, y) ↦ (y, x) the PLAIN swap. On the block spaces this is
    twisted_pairing(blocks); on "ccm" it is the same form evaluated on full operators (§7 logs)."""
    n = ops.shape[-1] // 2
    swapped = np.concatenate([ops[:, n:], ops[:, :n]], axis=1)          # J₀ D
    swapped = np.concatenate([swapped[:, :, n:], swapped[:, :, :n]], axis=2)  # J₀ D J₀
    return 0.5 * np.einsum("iab,jba->ij", swapped, ops)


def pairing(data: dict) -> np.ndarray:
    return twisted_pairing(data["blocks"]) if "blocks" in data else plain_swap_pairing(dirac_basis(data))


def sector_projector(copy: int, rows, cols) -> np.ndarray:
    """Projector onto the complex states at entries (i, j), i ∈ rows, j ∈ cols, of one copy of HFGen.

    Copy 1 = particles: rows weak (↑L, ↓L, ↑R, ↓R), columns lepton/colour. Copy 2 = antiparticles: entry
    (a, b) is the antiparticle of particle (b, a), so rows are lepton/colour and columns weak.
    Real basis index 2·(4i + j) + u, as in ncg_twist_codimension.realbasis.
    """
    P = np.zeros((64, 64))
    off = 0 if copy == 1 else 32
    for i in rows:
        for j in cols:
            for u in (0, 1):
                k = off + 2 * (4 * i + j) + u
                P[k, k] = 1.0
    return P


def quark_projector() -> np.ndarray:
    """P_q: quarks and antiquarks (both copies). Central for the CCM triple (§10b prediction 3)."""
    return sector_projector(1, range(4), (1, 2, 3)) + sector_projector(2, (1, 2, 3), range(4))


def lh_lepton_projector() -> np.ndarray:
    """P_LH: ν_L, e_L and their antiparticles. Central under the old T-only Γm space (§10a), not on D(Y)."""
    return sector_projector(1, (0, 1), (0,)) + sector_projector(2, (0,), (0, 1))


def twisted_pairing(blocks: np.ndarray) -> np.ndarray:
    """G[i,j] = tr(Eᵢ Eⱼ), signature (+5, −5, 0:38) (N-S14). Equals ½ tr(J₀ D J₀ D) for the PLAIN
    summand swap J₀ (x, y) ↦ (y, x). This is not Lean's swapJ, which also conjugate-transposes (§2b)."""
    return np.einsum("iab,jba->ij", blocks, blocks)
