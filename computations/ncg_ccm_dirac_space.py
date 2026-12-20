"""The admissible Dirac space under the FULL CCM conditions: is it D(Y) ≅ ℝ¹⁰? (2026-10-03)

CCM's classification (one generation, ν_R included): D satisfying the full condition set is exactly
D(Y), Y = (Y_ν, Y_e, Y_u, Y_d, Y_R). That is 5 complex numbers, so 10 real dimensions, with the quark
Yukawas colour-diagonal and colour-universal. Anything other than ℝ¹⁰ means the ansatz or the
order-one pairing is still off (build plan §2e). One rank computation.

Conditions on D (64×64 real on HFGen = particles ⊕ antiparticles):
  D = D*, ℂ-linear, odd for Γm = (L_χ, −R_χ), JD = DJ (swapJ), [D, π(ℂ_F)] = 0, and order-one
  [[D, π(a)], π°(b)] = 0 for CCM's π = (L w, L c), π° = (R c, R w).

EXACT DECOMPOSITION, not an ansatz. Every condition except D = D* and JD = DJ is block-diagonal on
the two copies; those two pair (1,1)↔(2,2) and (1,2)↔(2,1). So D = [[A, B], [Bᵀ, C A C]] with:
  A on copy 1 subject to its own conditions, with C A C subject to copy 2's (that imposes JD = DJ
    on the diagonal);
  B as in ncg_lepton_block_audit.ccm_T_basis (JD = DJ on the off-diagonal: B = C Bᵀ C).
dim = dim A + dim B. A random element is then re-checked against every condition at 64×64.

Run:  cd Formalization/computations && ../../Atlas/.venv/bin/python ncg_ccm_dirac_space.py
"""
import numpy as np

import ncg_lepton_block_audit as AU
from ncg_lepton_block_audit import F, K, P, op, lam_mats, solve, _cut, label, complex_support, lift_all
from ncg_twist_codimension import CONDS, constraints, nullspace

rng = np.random.default_rng(0)


def ccm_A_basis():
    gL, gR = K.Lc.astype(np.int64), K.Rc.astype(np.int64)
    Ci = np.rint(K.C).astype(np.int64)
    C11 = constraints(P, CONDS[0][1], CONDS[0][2], F.LA, F.RA, F.LB, F.RB)   # [[A, L w], R c] = 0
    cols = [C11, F.M_sa, op(lambda X: gL @ X + X @ gL), op(lambda X: X - X.T)]
    P2s = []
    for lam in ((1, 0), (0, 1)):
        Lw, _, Lc_, _ = (m.astype(np.int64) for m in lam_mats(lam))
        cols.append(op(lambda X, A=Lw: X @ A - A @ X))                       # ℂ_F on copy 1
        P2s.append(Lc_)
    Bas = nullspace(np.concatenate([c % P for c in cols], axis=1).T % P, P)
    E = lambda X: Ci @ X @ Ci                                               # copy-2 block = J A J
    Bas = _cut(Bas, lambda X: E(X) @ gR + gR @ E(X))                        # odd for −R_χ
    for P2 in P2s:
        Bas = _cut(Bas, lambda X, P2=P2: E(X) @ P2 - P2 @ E(X))             # ℂ_F on copy 2
    for _, P2, _, _ in AU.ccm_algebra():                                    # [[E, L c(a)], R w(b)] = 0
        for _, _, _, Q2 in AU.ccm_algebra():
            Bas = _cut(Bas, lambda X, P2=P2, Q2=Q2:
                       (E(X) @ P2 - P2 @ E(X)) @ Q2 - Q2 @ (E(X) @ P2 - P2 @ E(X)))
    return Bas


def full_D(A, B):
    C = K.C
    return np.block([[A, B], [B.T, C @ A @ C]])


def check_full(D, tol=1e-9):
    """Every CCM condition at 64×64."""
    Z = np.zeros((32, 32))
    G = np.block([[K.Lc, Z], [Z, -K.Rc]])
    J = np.block([[Z, K.C], [K.C, Z]])
    Mi = np.kron(np.eye(16), np.array([[0., -1.], [1., 0.]]))                # multiplication by i
    Mi2 = np.block([[Mi, Z], [Z, Mi]])
    out = {"self-adjoint": np.abs(D - D.T).max(), "odd Γm": np.abs(G @ D + D @ G).max(),
           "JD = DJ": np.abs(J @ D - D @ J).max(), "ℂ-linear": np.abs(Mi2 @ D - D @ Mi2).max()}
    cf = 0.0
    for lam in ((1, 0), (0, 1)):
        Lw, _, Lc_, _ = lam_mats(lam)
        Pi = np.block([[Lw, Z], [Z, Lc_]]).astype(float)
        cf = max(cf, np.abs(D @ Pi - Pi @ D).max())
    out["[D, ℂ_F]"] = cf
    o1 = 0.0
    for P1, P2, _, _ in AU.ccm_algebra():
        Pa = np.block([[P1, Z], [Z, P2]]).astype(float)
        for _, _, Q1, Q2 in AU.ccm_algebra():
            Qb = np.block([[Q1, Z], [Z, Q2]]).astype(float)
            Cm = D @ Pa - Pa @ D
            o1 = max(o1, np.abs(Cm @ Qb - Qb @ Cm).max())
    out["order-one (CCM)"] = o1
    return {k: v < tol for k, v in out.items()}


def main():
    A = lift_all(ccm_A_basis())
    B = lift_all(AU.ccm_T_basis(with_J=True))
    dim = len(A) + len(B)
    print(f"dim A (Yukawa block, determines S̄ = CAC) = {len(A)}   dim B (Majorana block) = {len(B)}")
    print(f"TOTAL admissible dim = {dim}    CCM prediction D(Y) ≅ ℝ¹⁰:  {'✓ MATCH' if dim == 10 else '✗ MISMATCH'}\n")

    print("Support of each basis element (copy-1 / copy-2 pairs):")
    for k, X in enumerate(A):
        names = sorted({(label(1, *o), label(1, *i)) for o, i in complex_support(X)})
        print(f"  A[{k}]: " + ", ".join(f"{a}↔{b}" for a, b in names if a < b))
    for k, X in enumerate(B):
        names = sorted({(label(1, *o), label(2, *i)) for o, i in complex_support(X)})
        print(f"  B[{k}]: " + ", ".join(f"{a}↔{b}" for a, b in names))

    # colour universality: in every A basis element the u (and d) couplings are equal across colours
    def coupling(X, o, i):
        p, q = 4 * o[0] + o[1], 4 * i[0] + i[1]
        return X[2 * p, 2 * q] + 1j * X[2 * p + 1, 2 * q]
    univ = all(np.allclose([coupling(X, (r_out, c), (r_in, c)) for c in (1, 2, 3)],
                           coupling(X, (r_out, 1), (r_in, 1)))
               for X in A for r_out, r_in in ((0, 2), (2, 0), (1, 3), (3, 1)))
    print(f"\nquark Yukawas colour-universal (same coupling for all 3 colours): {univ}")

    D = full_D(np.tensordot(rng.standard_normal(len(A)), A, 1), np.tensordot(rng.standard_normal(len(B)), B, 1))
    print("random element, every CCM condition at 64×64:", check_full(D))
    sec = np.zeros((64, 64))
    for r in (0, 1):                                                    # LH leptons: copy 1 (r,0), copy 2 (0,r)
        for k, (i, j) in ((0, (r, 0)), (32, (0, r))):
            p = 4 * i + j
            sec[k + 2 * p, k + 2 * p] = sec[k + 2 * p + 1, k + 2 * p + 1] = 1
    print(f"‖[P_LH-lepton, D]‖ for that random D: {np.linalg.norm(sec @ D - D @ sec):.3f}  "
          f"(> 0 ⇒ the Yukawas break the superselection sector)")


if __name__ == "__main__":
    main()
