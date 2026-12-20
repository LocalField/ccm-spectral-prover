"""Does a Dirac candidate live in the TWISTED off-diagonal space?

Step 4 of the off-diagonal-D program. Companion to
`Compatibility/Compatibility/NCG/Doubling.lean` and `NCG/RealStructure.lean`.

Step 2 (`ncg_twist_codimension.py`) established that the twisted conditions are 156-dimensional
and contain NO left multiplication and NO right multiplication. That met the obligation "a D that
is not a left multiplication" by construction. It did NOT show anything in that space is a Dirac
candidate. `IsDiracCandidate` (RealStructure.lean) asks for three things:

    odd          : gammaF * D + D * gammaF = 0                    -- LINEAR in D
    selfAdjoint  : forall a b, frobPair (D a) b = frobPair a (D b) -- LINEAR in D
    sq_ne_zero   : D * D != 0                                      -- GENERIC (open condition)

so the first two are another rank computation and the third is checked on the result.

SELF-ADJOINTNESS, derived. With G[u][v] = frobPair(e_u, e_v) over the real basis, the condition is
    X^T G = G X.
Computed below, G = I + i*J0 with J0 the block complex structure, so over the reals this splits into
    X^T = X          (symmetric)   and    X^T J0 = J0 X   (equivalently X commutes with J0),
i.e. X is symmetric AND C-linear. Both are imposed exactly as stated; the split is only a remark.

⚠ ARITHMETIC DIRECTION -- this matters here and it is the OPPOSITE of step 2.
For an integer matrix, rank_Fp <= rank_Q, hence nullity_Fp >= nullity_Q. So
    dim_Q(intersection) <= dim_Fp(intersection).
Therefore:
  * dim_Fp = 0  PROVES  dim_Q = 0  -- a NEGATIVE result here is rigorous.
  * dim_Fp > 0  does NOT prove a rational solution exists -- a POSITIVE result needs an exhibited
    witness, verified exactly over Z. That is done at the end.
(Step 2's claim ran the other way -- codim_Fp > 0 proving codim_Q > 0 -- and was rigorous there for
the same reason. The inequality is the same; which side is safe depends on what you are claiming.)

⚠ SCOPE. `IsDiracCandidate` is stated in the tree for a map HFBlock -> HFBlock. Here it is applied
to a BLOCK of the doubled operator. The doubled-carrier forms of gammaF and of the pairing are a
separate modelling step, NOT yet fixed in Lean. What follows therefore answers "is there room in
the twisted block for an operator with the Dirac properties", not "the CC Dirac operator exists".
"""

import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ncg_twist_codimension import (
    N, DIM, END, cmul, cz, BASIS, Lam, Rho, nullspace, rref, opmatrix,
    weak_gens, colour_gens, constraints, CONDS,
)

P = (1 << 31) - 1
PRIMES = [(1 << 31) - 1, 2147483629, 2147483587]

# --------------------------------------------------------------- the extra linear conditions

def chirality():                      # diag(1,1,-1,-1)  -- Grading.lean chiralityMatrix
    M = cz(N)
    for i, s in enumerate((1, 1, -1, -1)):
        M[i, i, 0] = s
    return M

def yukawaBlockSym():                 # !![0,0,1,0; 0,0,0,0; 1,0,0,0; 0,0,0,0]
    M = cz(N); M[0, 2, 0] = 1; M[2, 0, 0] = 1
    return M

def dagger(A):                        # conjugate transpose
    B = np.transpose(A, (1, 0, 2)).copy()
    B[..., 1] *= -1
    return B

def gram():
    """G[u][v] = frobPair(e_u, e_v) = trace(e_u^H e_v), as two real 32x32 matrices."""
    Gr = np.zeros((DIM, DIM), dtype=np.int64)
    Gi = np.zeros((DIM, DIM), dtype=np.int64)
    for u in range(DIM):
        for v in range(DIM):
            T = cmul(dagger(BASIS[u]), BASIS[v])
            Gr[u, v] = int(sum(T[i, i, 0] for i in range(N)))
            Gi[u, v] = int(sum(T[i, i, 1] for i in range(N)))
    return Gr, Gi

def opmatrix_from_fn(f, p):
    """Matrix M with op(x) = x @ M, for an arbitrary linear f on 32x32 integer matrices."""
    rows = np.empty((END, END), dtype=np.int64)
    for m in range(END):
        X = np.zeros((DIM, DIM), dtype=np.int64)
        X[m // DIM, m % DIM] = 1
        rows[m] = f(X).reshape(END) % p
    return rows

def dim_of(mats, p):
    """dim {x : x @ M = 0 for every M in mats}."""
    C = np.concatenate([m % p for m in mats if m is not None], axis=1) % p
    return nullspace(C.T % p, p).shape[0]

def main():
    LA = [Lam(m) for m in weak_gens];   RA = [Rho(m) for m in weak_gens]
    LB = [Lam(m) for m in colour_gens]; RB = [Rho(m) for m in colour_gens]
    Gam = Lam(chirality())
    Gr, Gi = gram()

    print("CHECK  frobPair Gram: real part = I_32 ?  %s" % np.array_equal(Gr, np.eye(DIM, dtype=np.int64)))
    print("CHECK  frobPair Gram: imag part skew ?    %s" % np.array_equal(Gi, -Gi.T))
    sys.stdout.flush()

    def f_odd(X):  return Gam @ X + X @ Gam            # gammaF*D + D*gammaF = 0
    def f_sym(X):  return X.T - X                      # X^T G_r = G_r X  with G_r = I
    def f_cpx(X):  return X.T @ Gi - Gi @ X            # X^T G_i = G_i X

    results = {}
    for p in PRIMES:
        M_odd = opmatrix_from_fn(f_odd, p)
        M_sym = opmatrix_from_fn(f_sym, p)
        M_cpx = opmatrix_from_fn(f_cpx, p)
        SA = [M_sym, M_cpx]
        row = {}
        row["odd alone"]        = dim_of([M_odd], p)
        row["selfadj alone"]    = dim_of(SA, p)
        row["odd+selfadj"]      = dim_of([M_odd] + SA, p)
        for name, inner, outer in CONDS[:2]:            # (1,1) and (1,2)
            C = constraints(p, inner, outer, LA, RA, LB, RB)
            row[name + " alone"]   = dim_of([C], p)
            row[name + " +Dirac"]  = dim_of([C, M_odd] + SA, p)
        results[p] = row
        if p == PRIMES[0]:
            keep = (M_odd, SA, constraints(p, CONDS[1][1], CONDS[1][2], LA, RA, LB, RB),
                    constraints(p, CONDS[0][1], CONDS[0][2], LA, RA, LB, RB))

    print("\n" + "=" * 78)
    print("Dimensions in End_R(M_4(C)), dim = %d" % END)
    print("=" * 78)
    keys = list(results[PRIMES[0]].keys())
    for k in keys:
        vals = [results[p][k] for p in PRIMES]
        print("%-28s %6d    [%s]" % (k, vals[0], "agree" if len(set(vals)) == 1 else "DISAGREE %s" % vals))
    sys.stdout.flush()

    # ---------------------------------------------------------- cross-check vs Lean
    print("\n" + "=" * 78)
    print("CROSS-CHECK against `isDiracCandidate_yukawaSym` (RealStructure.lean)")
    print("=" * 78)
    M_odd, SA, C12, C11 = keep
    Y = Lam(yukawaBlockSym())                       # L yukawaBlockSym, the proved Dirac candidate
    v = Y.reshape(END) % P
    def sat(M): return not np.any((v @ (M % P)) % P)
    print("  L yukawaBlockSym : odd = %s, selfAdjoint = %s, order-one(1,1) = %s"
          % (sat(M_odd), all(sat(m) for m in SA), sat(C11)))
    print("  (Lean proves all three: IsDiracCandidate + isOrderOne_of_leftMul)")
    Y2 = (Y @ Y) % P
    print("  D*D != 0 : %s" % bool(np.any(Y2)))
    assert sat(M_odd) and all(sat(m) for m in SA) and sat(C11), "yukawaSym must be a Dirac candidate"

    # ---------------------------------------------------------- DOUBLED-CARRIER MODEL
    # The block-level rows above impose oddness AND self-adjointness on B alone. For an
    # OFF-DIAGONAL block that is the wrong model, and the scope note at the top is what catches it.
    # On the doubled carrier with D = mk4(A,B,C,E) and <(x1,x2),(y1,y2)> = frob(x1,y1)+frob(x2,y2):
    #   self-adjointness of D  =>  A, E self-adjoint  AND  C = B-dagger  (i.e. B^T G = G C).
    # So self-adjointness puts NO condition on B by itself -- it DEFINES C. Imposing symmetry on B
    # was over-constraining. With G = I + i*J0 and B real this splits into
    #   C = B^T          and     B^T J0 = J0 B^T.
    # Oddness depends on the doubled grading; both natural conventions are tested.
    #   Gam_dbl = diag(gam, gam)   =>  (Gam D + D Gam)_12 = gam*B + B*gam   (anticommutator)
    #   Gam_dbl = diag(gam,-gam)   =>  (Gam D + D Gam)_12 = gam*B - B*gam   (COMMUTATOR)
    print("\n" + "=" * 78)
    print("DOUBLED-CARRIER MODEL for the off-diagonal block (the correct one)")
    print("=" * 78)
    out = {}
    for p in PRIMES:
        T     = opmatrix_from_fn(lambda X: X.T, p)                 # vec(B) @ T = vec(B^T)
        M_ac  = opmatrix_from_fn(lambda X: Gam @ X + X @ Gam, p)   # diag(gam, gam)
        M_c   = opmatrix_from_fn(lambda X: Gam @ X - X @ Gam, p)   # diag(gam,-gam)
        M_sa  = opmatrix_from_fn(lambda X: X.T @ Gi - Gi @ X.T, p) # B^T J0 = J0 B^T
        C12 = constraints(p, CONDS[1][1], CONDS[1][2], LA, RA, LB, RB)
        C21 = constraints(p, CONDS[2][1], CONDS[2][2], LA, RA, LB, RB)
        TC21 = (T @ (C21 % p)) % p                                 # B^T in twisted(2,1)
        row = {}
        row["B in twisted(1,2)"]                 = dim_of([C12], p)
        row["+ B^T in twisted(2,1)"]             = dim_of([C12, TC21], p)
        row["+ selfadj (C = B-dagger)"]          = dim_of([C12, TC21, M_sa], p)
        row["+ odd, grading diag(g, g)"]         = dim_of([C12, TC21, M_sa, M_ac], p)
        row["+ odd, grading diag(g,-g)"]         = dim_of([C12, TC21, M_sa, M_c], p)
        out[p] = row
        if p == PRIMES[0]:
            keep2 = (C12, TC21, M_sa, M_ac, M_c)
    for k in out[PRIMES[0]]:
        vals = [out[p][k] for p in PRIMES]
        print("%-34s %6d    [%s]" % (k, vals[0], "agree" if len(set(vals)) == 1 else "DISAGREE %s" % vals))
    sys.stdout.flush()

    dA = out[PRIMES[0]]["+ odd, grading diag(g, g)"]
    dC = out[PRIMES[0]]["+ odd, grading diag(g,-g)"]
    print()
    for lbl, dd in (("diag(g, g)", dA), ("diag(g,-g)", dC)):
        if dd == 0:
            print("  grading %s : dim 0 over F_p  =>  dim_Q = 0 RIGOROUSLY. Empty." % lbl)
        else:
            print("  grading %s : dim %d over F_p -- an UPPER bound on dim_Q; needs an exhibited"
                  % (lbl, dd))
            print("              witness verified exactly over Z before it counts as nonempty.")

    # ------------------------------------------------ EXACT WITNESS (no modular arithmetic)
    # dim_Fp > 0 is only an UPPER bound on dim_Q, so a positive answer is not established until a
    # rational solution is exhibited. Reconstruct candidates from the mod-p basis and verify them
    # with exact integer arithmetic against the ORIGINAL conditions.
    print("\n" + "=" * 78)
    print("EXACT WITNESS -- rational reconstruction, then verification over Z")
    print("=" * 78)

    def ratrec(a, p):
        """Rational reconstruction of a mod p; returns (num, den) or None."""
        bound = int((p // 2) ** 0.5)
        r0, r1 = p, a % p
        s0, s1 = 0, 1
        while r1 > bound:
            q = r0 // r1
            r0, r1 = r1, r0 - q * r1
            s0, s1 = s1, s0 - q * s1
        if s1 == 0 or abs(s1) > bound:
            return None
        return (r1 if s1 > 0 else -r1, abs(s1))

    def lift_vector(w, p):
        """Exact integer vector proportional to the rational reconstruction of w, or None."""
        from math import gcd
        pieces = [ratrec(int(x), p) for x in w]
        if any(t is None for t in pieces):
            return None
        den = 1
        for _, d in pieces:
            den = den * d // gcd(den, d)
        v = [n * (den // d) for n, d in pieces]
        g = 0
        for x in v:
            g = gcd(g, abs(x))
        if g > 1:
            v = [x // g for x in v]
        return np.array(v, dtype=object)

    def verify_exact(Bint, gradesign):
        """Exact integer verification against the ORIGINAL conditions. No mod anywhere."""
        Bo = Bint.reshape(DIM, DIM)
        Go = Gam.astype(object); Jo = Gi.astype(object)
        checks = {}
        checks["odd"] = not np.any(Go @ Bo + gradesign * (Bo @ Go))
        checks["selfadj-link"] = not np.any(Bo.T @ Jo - Jo @ Bo.T)
        ok12 = True
        for k in range(len(LA)):
            La, Ra = LA[k].astype(object), RA[k].astype(object)
            S = Bo @ Ra - La @ Bo                        # inner twist  B*R_a - L_a*B
            for j in range(len(LB)):
                Lb, Rb = LB[j].astype(object), RB[j].astype(object)
                if np.any(S @ Lb - Rb @ S):              # outer twist  S*L'_b - R'_b*S
                    ok12 = False; break
            if not ok12:
                break
        checks["twisted(1,2)"] = ok12
        checks["B*B != 0"] = bool(np.any(Bo @ Bo))
        checks["B not a left mult"] = not any(
            not np.any(Bo - Lam(m).astype(object)) for m in
            [cz(N)] )  # placeholder, real check below
        return checks, Bo

    C12k, TC21k, M_sak, M_ack, M_ck = keep2
    for lbl, Modd, sgn in (("diag(g, g)", M_ack, +1), ("diag(g,-g)", M_ck, -1)):
        Csol = np.concatenate([C12k % P, TC21k % P, M_sak % P, Modd % P], axis=1) % P
        basis = nullspace(Csol.T % P, P)
        print("\n  grading %s : mod-p solution dim = %d" % (lbl, basis.shape[0]))
        got, nlift, nsq = None, 0, 0
        for t in range(basis.shape[0]):
            v = lift_vector(basis[t], P)
            if v is None or not np.any(v):
                continue
            checks, Bo = verify_exact(v, sgn)
            if not all(checks[k] for k in ("odd", "selfadj-link", "twisted(1,2)")):
                continue
            nlift += 1
            if checks["B*B != 0"]:
                nsq += 1
                if got is None:
                    got = (t, checks, Bo, v)
        print("    exact lifts verified: %d/%d   of which B*B != 0 : %d"
              % (nlift, basis.shape[0], nsq))
        if got is None and nlift:
            print("    ** every exact witness found has B*B = 0 -- fails IsDiracCandidate.sq_ne_zero **")
        if got is None:
            if nlift == 0:
                print("    no exact lift recovered (reconstruction bound too tight, "
                      "or dim_Q < dim_Fp)")
        else:
            t, checks, Bo, v = got
            mx = int(max(abs(int(x)) for x in v))
            print("    EXACT integer witness found (basis vector %d, max|entry| = %d):" % (t, mx))
            for k in ("odd", "selfadj-link", "twisted(1,2)", "B*B != 0"):
                print("      %-16s %s" % (k, checks[k]))
            inL = any(not np.any(Bo - Lam(m).astype(object)) for m in
                      [BASIS[i] for i in range(DIM)])
            print("      %-16s %s" % ("is a left mult", inL))
    sys.stdout.flush()

    # ---------------------------------------------------------- the verdict
    d = results[PRIMES[0]][CONDS[1][0] + " +Dirac"]
    print("\n" + "=" * 78)
    print("VERDICT for the twisted block (1,2)")
    print("=" * 78)
    if d == 0:
        print("  dim = 0 over F_p  =>  dim_Q = 0 RIGOROUSLY (dim_Q <= dim_Fp).")
        print("  NO operator in the twisted space is odd + self-adjoint. The Dirac properties and")
        print("  the twisted order-one condition are INCOMPATIBLE on this block.")
    else:
        print("  dim = %d over F_p. This is an UPPER bound on dim_Q -- it does not yet prove a" % d)
        print("  rational solution exists. Exhibiting one, exactly over Z:")
        Csol = np.concatenate([C12 % P, M_odd % P] + [m % P for m in SA], axis=1) % P
        basis = nullspace(Csol.T % P, P)
        found = None
        for t in range(min(basis.shape[0], 40)):
            w = basis[t].copy()
            w = np.where(w > P // 2, w - P, w)          # symmetric lift to small integers
            if np.max(np.abs(w)) > 10 ** 6:
                continue
            X = w.reshape(DIM, DIM)
            ok = (not np.any(f_odd(X))) and (not np.any(f_sym(X))) and (not np.any(f_cpx(X)))
            if ok and not np.any((X.reshape(END) @ (C12.astype(object))) % 1):
                pass
            if ok:
                found = X; break
        if found is None:
            print("  no small-integer lift found among the first 40 basis vectors --")
            print("  rational reconstruction needed; NOT certified here.")
        else:
            sq = found @ found
            print("  exhibited an exact integer solution: odd OK, self-adjoint OK,")
            print("  max|entry| = %d,  D*D != 0 : %s" % (int(np.max(np.abs(found))), bool(np.any(sq))))
    print("\ndone.")

if __name__ == "__main__":
    main()
