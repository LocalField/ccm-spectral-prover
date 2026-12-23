"""KO signs against one grading, and the local gauge of θ ↦ D² on the J-compatible span.

Two questions, both answered by linear algebra:

1. DoubledKO.lean proves J Γ J = −Γ° where Γ = gammaGen = prodEnd(L_χ, −L_χ) (what D is odd against)
   and Γ° = prodEnd(R_χ, −R_χ). Those are different gradings, so the sign is proved against a
   transported grading. The mixed grading Γ_m = prodEnd(L_χ, −R_χ) satisfies J Γ_m J = −Γ_m against
   itself. This script computes every relation, and the dimension of the admissible Dirac space when
   oddness is imposed against Γ_m instead of Γ.

2. The local gauge at θ (for the recovery problem in `model/spectral/identify.py`) is
   {E admissible : {D, E} = 0}, the kernel of the derivative of θ ↦ D².
   Computed on the 48-span (all admissible blocks) and on the 18-span (J-compatible, ε′ = +1).

Run, from the repository root:  .venv/bin/python computations/ncg_kosign_grading.py
"""
import contextlib
import io

import numpy as np

with contextlib.redirect_stdout(io.StringIO()):
    import ncg_form_signature as F
from ncg_twist_codimension import BASIS, DIM, Lam, Rho, cmul, nullspace
from ncg_dirac_intersect import P, chirality, dagger

rng = np.random.default_rng(0)
Z = np.zeros((DIM, DIM))
I32 = np.eye(DIM)


def coords(M):
    return np.array([sum(cmul(dagger(b), M)[i, i, 0] for i in range(4)) for b in BASIS], float)


C = np.stack([coords(dagger(b)) for b in BASIS], axis=1)         # x ↦ xᴴ
J = np.block([[Z, C], [C, Z]])                                    # swapJ
Lc, Rc = Lam(chirality()).astype(float), Rho(chirality()).astype(float)
gradings = {
    "Γ   = (L, −L)  [gammaGen]": np.block([[Lc, Z], [Z, -Lc]]),
    "Γ°  = (R, −R)  [gammaOppGen]": np.block([[Rc, Z], [Z, -Rc]]),
    "Γm  = (L, −R)  [mixed]": np.block([[Lc, Z], [Z, -Rc]]),
    "Γm' = (R, −L)  [mixed, flipped]": np.block([[Rc, Z], [Z, -Lc]]),
}


def dirac(B):
    return np.block([[Z, B], [B.T, Z]])


def admissible_space(odd_fn):
    """Exact basis: twisted order-one (1,2), Bᵀ twisted (2,1), the M_sa condition, and oddness via odd_fn."""
    odd = F.opmatrix_from_fn(odd_fn, P)
    ns = nullspace(np.concatenate([F.C12 % P, F.TC21 % P, F.M_sa % P, odd % P], axis=1).T % P, P)
    return np.stack([F.lift(ns[t], P).reshape(DIM, DIM) for t in range(ns.shape[0])]).astype(float)


def span_dim(vectors, tol=1e-9):
    s = np.linalg.svd(np.stack([v.ravel() for v in vectors], 1), compute_uv=False)
    return int((s > tol * s[0]).sum()) if len(s) else 0


def subspace(blocks, eps):
    """θ-coordinates of the subspace with JD = ε′DJ, i.e. B = ε′·C Bᵀ C."""
    M = np.stack([(e - eps * C @ e.T @ C).ravel() for e in blocks], axis=1)
    _, s, Vh = np.linalg.svd(M)
    return Vh[(s > 1e-9 * s[0]).sum():].T


def gauge_dim(blocks, V, trials=3):
    """dim{E ∈ span : {D, E} = 0} at random D in the same span, and whether I lies in the image."""
    out = []
    for _ in range(trials):
        Bs = [np.tensordot(V[:, k], blocks, 1) for k in range(V.shape[1])]
        D = dirac(sum(rng.standard_normal() * B for B in Bs))
        images = [D @ dirac(B) + dirac(B) @ D for B in Bs]
        rank = span_dim(images)
        A = np.stack([x.ravel() for x in images], 1)
        resid = np.linalg.norm(A @ np.linalg.lstsq(A, np.eye(2 * DIM).ravel(), rcond=None)[0]
                               - np.eye(2 * DIM).ravel())
        out.append((V.shape[1] - rank, resid))
    return out


def main():
    E48 = admissible_space(lambda X: F.Gam @ X - X @ F.Gam)          # the space for gammaGen (commutator)
    Y = (Lam(_e00()) @ Rho(_e00())).astype(float)
    D_wit = dirac(Y)
    D_gen = dirac(np.tensordot(rng.standard_normal(len(E48)), E48, 1))
    print(f"J² = 1: {np.allclose(J @ J, np.eye(2 * DIM))}\n")
    print(f"{'grading':34s} {'G²=1':>5} {'JGJ=+G':>7} {'JGJ=−G':>7} {'D_wit odd':>10} {'D_gen odd':>10}")
    for name, G in gradings.items():
        JGJ = J @ G @ J
        print(f"{name:34s} {str(np.allclose(G @ G, np.eye(2*DIM))):>5} {str(np.allclose(JGJ, G)):>7} "
              f"{str(np.allclose(JGJ, -G)):>7} {str(np.allclose(G @ D_wit + D_wit @ G, 0)):>10} "
              f"{str(np.allclose(G @ D_gen + D_gen @ G, 0)):>10}")

    # Admissible space with oddness imposed against Γm instead of Γ: for off-diagonal D = mk4 0 B Bᵀ 0,
    # {Γm, D} = 0  ⟺  L_χ B − B R_χ = 0 (and the mirror on Bᵀ, which the transpose constraint carries).
    Em = admissible_space(lambda X: F.Gam @ X - X @ Rc.astype(np.int64))
    sq = [np.allclose(b @ b, 0) for b in Em]
    print(f"\nadmissible span, odd vs Γ  (shipped): dim {len(E48)}")
    print(f"admissible span, odd vs Γm (mixed)  : dim {len(Em)}   "
          f"square-zero basis elements: {sum(sq)}/{len(Em)}")
    if len(Em):
        Dm = dirac(np.tensordot(rng.standard_normal(len(Em)), Em, 1))
        Gm = gradings["Γm  = (L, −R)  [mixed]"]
        print(f"  generic D in that span: odd vs Γm {np.allclose(Gm @ Dm + Dm @ Gm, 0)}, "
              f"self-adjoint {np.allclose(Dm, Dm.T)}, D² ≠ 0 {not np.allclose(Dm @ Dm, 0)}")
        for eps in (+1, -1):
            print(f"  … with JD = {eps:+d}DJ as well: dim {subspace(Em, eps).shape[1]}")

    print("\nM2 local gauge  dim{E : {D,E} = 0}  (3 random D; and is I in the image of E ↦ {D,E}?)")
    rows = [("Γ : 48-span (all admissible)", E48, np.eye(len(E48))),
            ("Γ : 18-span (JD = +DJ)", E48, subspace(E48, +1)),
            ("Γ :  6-span (JD = −DJ)", E48, subspace(E48, -1))]
    if len(Em):
        rows += [("Γm: 76-span (all admissible)", Em, np.eye(len(Em))),
                 ("Γm: J-even span (JD = +DJ)", Em, subspace(Em, +1)),
                 ("Γm: J-odd  span (JD = −DJ)", Em, subspace(Em, -1))]
    for label, blocks, V in rows:
        res = gauge_dim(blocks, V)
        print(f"  {label:30s} span dim {V.shape[1]:>2}: gauge dims {[g for g, _ in res]}   "
              f"‖{{D,E}} − I‖ min {min(r for _, r in res):.2e}")


def _e00():
    from ncg_twist_codimension import cz
    e = cz(4)
    e[0, 0, 0] = 1
    return e


if __name__ == "__main__":
    main()
