"""Lepton-block audit: Γm and the admissible Dirac support on the 32 labelled states.

On the block space of `model/spectral/admissible.py` ("mixed": only the particle↔antiparticle block is nonzero), the
left-handed leptons form a superselection sector: there is no LH–RH lepton coupling, and an LH Majorana-type term is
present. In the Standard Model it is the other way round: Dirac Yukawas couple L↔R
inside the particle copy (CCM's S block), and the ONLY particle↔antiparticle entry is ν_R↔ν̄_R (the
T block). A left-handed Majorana term is forbidden, and CCM exclude such terms by requiring
[D, ℂ_F] = 0. The tables below compare the grading, the ansatz and the conditions with CCM's, one at a time.

LABELS (from the definitions, WeakColour.lean / ncg_twist_codimension.py):
  copy 1 = particles, entry (r, c):  r ∈ {0:↑L, 1:↓L, 2:↑R, 3:↓R}  (ℍ on rows 0–1; λ on row 2, λ̄ on 3)
                                     c ∈ {0: lepton, 1–3: colour}  ("the lepton is the fourth colour")
  copy 2 = antiparticles: swapJ(x, y) = (yᴴ, xᴴ) transposes, so copy-2 entry (a, b) is the
           antiparticle of particle (b, a): rows = lepton/colour, columns = weak.
  Real basis index = 2·(4i + j) + u (u = Re/Im), as in realbasis().

CCM reference (one generation, ν_R included, KO-dimension 6):
  γ_F: L particles = +1, R particles = −1 (relative convention), antiparticle = −(its particle)
  S (particle → particle): Yukawas ν_L↔ν_R, e_L↔e_R, u_L↔u_R, d_L↔d_R, colour-diagonal
  T (particle ↔ antiparticle): ν_R ↔ ν̄_R ONLY

Run:  cd computations && ../.venv/bin/python ncg_lepton_block_audit.py
"""
import numpy as np

import ncg_kosign_grading as K                       # F (exact machinery), admissible_space, P, …
from ncg_twist_codimension import CONDS, constraints, nullspace, cmul, Lam, Rho
from ncg_dirac_intersect import P, chirality

F = K.F
ROW = ["↑L", "↓L", "↑R", "↓R"]


def particle(r, c):
    if c == 0:
        return ["ν_L", "e_L", "ν_R", "e_R"][r]
    return ["u_L", "d_L", "u_R", "d_R"][r] + f"{c}"


def label(copy, i, j):
    """Name of the complex state at matrix entry (i, j) of the given copy."""
    return particle(i, j) if copy == 1 else particle(j, i) + "̄"


def gamma_value(copy, i, j, grading):
    """Diagonal value of a grading on the state at entry (i, j)."""
    chi = [1, 1, -1, -1]
    if copy == 1:
        return chi[i]                                # both gradings act as L_χ on copy 1 (rows)
    if grading == "mixed":
        return -chi[j]                               # −R_χ: right mult, so the column (weak index)
    return -chi[i]                                   # gammaGen, −L_χ: rows of copy 2 = lepton/colour


def ccm_gamma(copy, i, j):
    chi = [1, 1, -1, -1]
    return chi[i] if copy == 1 else -chi[j]          # antiparticle = −(its particle)


def complex_support(X, tol=1e-9):
    """Pairs (out, in) of complex entries with nonzero coupling; asserts ℂ-linearity."""
    pairs = set()
    for p in range(16):
        for q in range(16):
            a, b = X[2 * p, 2 * q], X[2 * p + 1, 2 * q]
            assert abs(X[2 * p + 1, 2 * q + 1] - a) < tol and abs(X[2 * p, 2 * q + 1] + b) < tol, "not ℂ-linear"
            if abs(a) > tol or abs(b) > tol:
                pairs.add((divmod(p, 4), divmod(q, 4)))
    return pairs


def solve(cols):
    ns = nullspace(np.concatenate([c % P for c in cols], axis=1).T % P, P)
    return np.stack([F.lift(ns[t], P).reshape(F.DIM, F.DIM) for t in range(ns.shape[0])]).astype(float) \
        if ns.shape[0] else np.zeros((0, F.DIM, F.DIM))


def op(fn):
    return F.opmatrix_from_fn(fn, P)


def lam_mats(lam):
    """CCM ℂ_F element (λ, λ, 0): π on particles = L weakMat(λ, diag(λ, λ̄)); on antiparticles = L colourMat(λ, 0)."""
    w = np.zeros((4, 4, 2), dtype=np.int64)
    c = np.zeros((4, 4, 2), dtype=np.int64)
    re, im = lam
    for k, (s_re, s_im) in enumerate([(re, im), (re, -im), (re, im), (re, -im)]):
        w[k, k] = (s_re, s_im)
    c[0, 0] = (re, im)
    return Lam(w), Rho(w), Lam(c), Rho(c)


def show_pairs(title, blocks, copy_out, copy_in):
    sup = set()
    for X in blocks:
        sup |= complex_support(X)
    names = sorted({(label(copy_out, *o), label(copy_in, *i)) for o, i in sup})
    lep = [n for n in names if n[0][0] in "νe" and n[1][0] in "νe"]
    print(f"  {title}: {len(blocks)}-dim, {len(names)} coupled pairs; lepton-only pairs:")
    print("    " + (", ".join(f"{a}↔{b}" for a, b in lep) if lep else "(none)"))
    return names


def main():
    gL, gR = K.Lc.astype(np.int64), K.Rc.astype(np.int64)
    print("=== 1. Γm vs CCM γ_F on the 32 states (copy, entry → label: Γm / shipped / CCM) ===")
    mismatch_m = mismatch_s = 0
    for copy in (1, 2):
        row = []
        for i in range(4):
            for j in range(4):
                gm, gs, gc = gamma_value(copy, i, j, "mixed"), gamma_value(copy, i, j, "shipped"), ccm_gamma(copy, i, j)
                mismatch_m += gm != gc
                mismatch_s += gs != gc
                if j in (0, 1):                      # leptons and one colour, to keep it readable
                    row.append(f"{label(copy, i, j)}:{gm:+d}/{gs:+d}/{gc:+d}")
        print(f"  copy {copy}: " + "  ".join(row))
    print(f"  mismatches vs CCM γ_F over all 32 states:  Γm {mismatch_m}   shipped {mismatch_s}")

    print("\n=== 2. Admissible support (the model's D is mk4 0 B Bᵀ 0: T-type block only, S ≡ 0 by ansatz) ===")
    T_m = K.admissible_space(lambda X: gL @ X - X @ gR)
    T_s = K.admissible_space(lambda X: gL @ X - X @ gL)
    show_pairs("T, Γm      (B: copy2 → copy1)", T_m, 1, 2)
    show_pairs("T, shipped (B: copy2 → copy1)", T_s, 1, 2)
    C11 = constraints(P, CONDS[0][1], CONDS[0][2], F.LA, F.RA, F.LB, F.RB)
    S = solve([C11, F.M_sa, op(lambda X: gL @ X + X @ gL)])     # odd for L_χ on copy 1: L ↔ R
    print("  S block (copy1 → copy1; order-one (1,1), ℂ-linear, odd for L_χ), NEVER in the model:")
    show_pairs("S", S, 1, 1)

    print("\n=== 3. Is [D, ℂ_F] = 0 among the admissibility conditions? ===")
    print("  conditions used for T: twisted order-one (1,2), Bᵀ twisted (2,1), M_sa (ℂ-linear), oddness.")
    print("  → [D, ℂ_F] = 0 is NOT among them. Imposing it (λ ∈ {1, i}):")
    for rep in ("CCM π = (L w, L c)", "tree bimodLOpp = (L w, R w)", "tree bimodROpp = (R c, L c)"):
        colsT, colsS = [], []
        for lam in ((1, 0), (0, 1)):
            Lw, Rw, Lc_, Rc_ = (m.astype(np.int64) for m in lam_mats(lam))
            P1, P2 = {"CCM π = (L w, L c)": (Lw, Lc_), "tree bimodLOpp = (L w, R w)": (Lw, Rw),
                      "tree bimodROpp = (R c, L c)": (Rc_, Lc_)}[rep]
            colsT += [op(lambda X, P1=P1, P2=P2: X @ P2 - P1 @ X), op(lambda X, P1=P1, P2=P2: X.T @ P1 - P2 @ X.T)]
            colsS += [op(lambda X, P1=P1: X @ P1 - P1 @ X)]
        oddm = op(lambda X: gL @ X - X @ gR)
        Tc = solve([F.C12, F.TC21, F.M_sa, oddm] + colsT)
        Sc = solve([C11, F.M_sa, op(lambda X: gL @ X + X @ gL)] + colsS)
        print(f"  — {rep}:")
        show_pairs("T, Γm + ℂ_F", Tc, 1, 2)
        show_pairs("S + ℂ_F", Sc, 1, 1)

    ccm_order_one_T()


def _cut(Bas, fn):
    """Restrict a mod-p row basis (d × 1024) to the members X with fn(X) ≡ 0."""
    if Bas.shape[0] == 0:
        return Bas
    Out = np.stack([fn(Bas[t].reshape(F.DIM, F.DIM)).reshape(-1) for t in range(Bas.shape[0])]) % P
    c = nullspace(Out.T % P, P)
    return (c @ Bas) % P if c.shape[0] else np.zeros((0, Bas.shape[1]), dtype=np.int64)


def ccm_algebra():
    """Basis of A_F as CCM pairs (P1, P2, Q1, Q2): π(a) = (P1, P2) = (L w(a), L c(a)) on (copy 1, copy 2),
    π°(b) = (Q1, Q2) = (R c(b), R w(b)) = Jπ(b*)J⁻¹."""
    from ncg_twist_codimension import weakMat, colourMat, cz, e3, q1, qI, qJ, qK, ONE, IMU
    Z0 = np.zeros((F.DIM, F.DIM), dtype=np.int64)
    alg = ([(Lam(weakMat(u, cz(2))), Lam(colourMat(u, cz(3))), Rho(colourMat(u, cz(3))), Rho(weakMat(u, cz(2))))
            for u in (ONE, IMU)]
           + [(Lam(weakMat(np.array([0, 0]), q)), Z0, Z0, Rho(weakMat(np.array([0, 0]), q)))
              for q in (q1, qI, qJ, qK)]
           + [(Z0, Lam(colourMat(np.array([0, 0]), m)), Rho(colourMat(np.array([0, 0]), m)), Z0)
              for m in e3])
    return [tuple(np.asarray(x, dtype=np.int64) for x in t) for t in alg]


def ccm_T_basis(with_J=True):
    """Exact mod-p row basis of the (1,2) block B (D = mk4 0 B Bᵀ 0) under the full CCM conditions."""
    gL, gR = K.Lc.astype(np.int64), K.Rc.astype(np.int64)
    start = [F.M_sa, op(lambda X: gL @ X - X @ gR)]
    for lam in ((1, 0), (0, 1)):
        Lw, _, Lc_, _ = (m.astype(np.int64) for m in lam_mats(lam))
        start += [op(lambda X, A=Lw, B=Lc_: X @ B - A @ X), op(lambda X, A=Lw, B=Lc_: X.T @ A - B @ X.T)]
    Bas = nullspace(np.concatenate([c % P for c in start], axis=1).T % P, P)
    alg = ccm_algebra()
    for P1, P2, _, _ in alg:
        for _, _, Q1, Q2 in alg:
            Bas = _cut(Bas, lambda X, P1=P1, P2=P2, Q1=Q1, Q2=Q2:
                       (X @ P2 - P1 @ X) @ Q2 - Q1 @ (X @ P2 - P1 @ X))
            Bas = _cut(Bas, lambda X, P1=P1, P2=P2, Q1=Q1, Q2=Q2:
                       (X.T @ P1 - P2 @ X.T) @ Q1 - Q2 @ (X.T @ P1 - P2 @ X.T))
    if with_J:
        Ci = np.rint(K.C).astype(np.int64)
        Bas = _cut(Bas, lambda X: X - Ci @ X.T @ Ci)
    return Bas


def lift_all(Bas):
    return (np.stack([F.lift(Bas[t], P).reshape(F.DIM, F.DIM) for t in range(Bas.shape[0])]).astype(float)
            if Bas.shape[0] else np.zeros((0, F.DIM, F.DIM)))


def ccm_order_one_T():
    """T block under CCM's order-one: π(a) = (L w(a), L c(a)), π°(b) = Jπ(b*)J⁻¹ = (R c(b), R w(b)).

    The twisted condition of `Doubling.lean` instead pairs (L w, R w) with (R c, L c). Copy 1 agrees; the
    cross-copy pairing does not, and the T block is exactly what feels the cross-copy pairing."""
    from ncg_twist_codimension import weakMat, colourMat, cz, e3, q1, qI, qJ, qK, ONE, IMU
    gL, gR = K.Lc.astype(np.int64), K.Rc.astype(np.int64)
    Z0 = np.zeros((F.DIM, F.DIM), dtype=np.int64)
    alg = ([(Lam(weakMat(u, cz(2))), Lam(colourMat(u, cz(3))), Rho(colourMat(u, cz(3))), Rho(weakMat(u, cz(2))))
            for u in (ONE, IMU)]                                             # λ part: both legs
           + [(Lam(weakMat(np.array([0, 0]), q)), Z0, Z0, Rho(weakMat(np.array([0, 0]), q)))
              for q in (q1, qI, qJ, qK)]                                     # ℍ part
           + [(Z0, Lam(colourMat(np.array([0, 0]), m)), Rho(colourMat(np.array([0, 0]), m)), Z0)
              for m in e3])                                                  # M₃ part
    alg = [tuple(np.asarray(x, dtype=np.int64) for x in t) for t in alg]
    # start: ℂ-linear, odd for Γm, [D, π(ℂ_F)] = 0  (B: copy2 → copy1 is the top-right block)
    start = [F.M_sa, op(lambda X: gL @ X - X @ gR)]
    for lam in ((1, 0), (0, 1)):
        Lw, _, Lc_, _ = (m.astype(np.int64) for m in lam_mats(lam))
        start += [op(lambda X, A=Lw, B=Lc_: X @ B - A @ X), op(lambda X, A=Lw, B=Lc_: X.T @ A - B @ X.T)]
    Bas = nullspace(np.concatenate([c % P for c in start], axis=1).T % P, P)
    for P1, P2, _, _ in alg:                         # [[D, π(a)], π°(b)] = 0, both off-diagonal blocks
        for _, _, Q1, Q2 in alg:
            Bas = _cut(Bas, lambda X, P1=P1, P2=P2, Q1=Q1, Q2=Q2:
                       (X @ P2 - P1 @ X) @ Q2 - Q1 @ (X @ P2 - P1 @ X))
            Bas = _cut(Bas, lambda X, P1=P1, P2=P2, Q1=Q1, Q2=Q2:
                       (X.T @ P1 - P2 @ X.T) @ Q1 - Q2 @ (X.T @ P1 - P2 @ X.T))
    blocks = (np.stack([F.lift(Bas[t], P).reshape(F.DIM, F.DIM) for t in range(Bas.shape[0])]).astype(float)
              if Bas.shape[0] else np.zeros((0, F.DIM, F.DIM)))
    print("\n=== 4. T block under CCM's own order-one (π, π°) + Γm-odd + ℂ-linear + ℂ_F ===")
    names = show_pairs("T, CCM order-one", blocks, 1, 2)
    print("  all coupled pairs: " + (", ".join(f"{a}↔{b}" for a, b in names) if names else "(none)"))
    # + JD = DJ (ε′ = +1; CCM's condition (iii)). For D = mk4 0 B Bᵀ 0 and J = [[0,C],[C,0]]: B = C Bᵀ C.
    from ncg_kosign_grading import C as Cf
    Ci = np.rint(Cf).astype(np.int64)
    BasJ = _cut(Bas, lambda X: X - Ci @ X.T @ Ci)
    blocksJ = (np.stack([F.lift(BasJ[t], P).reshape(F.DIM, F.DIM) for t in range(BasJ.shape[0])]).astype(float)
               if BasJ.shape[0] else np.zeros((0, F.DIM, F.DIM)))
    print("\n=== 5. … and JD = DJ (ε′ = +1), the full CCM condition set for T ===")
    namesJ = show_pairs("T, CCM conditions", blocksJ, 1, 2)
    print("  all coupled pairs: " + (", ".join(f"{a}↔{b}" for a, b in namesJ) if namesJ else "(none)"))


if __name__ == "__main__":
    main()
