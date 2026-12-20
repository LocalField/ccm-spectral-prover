"""Codimension of the four block conditions on the Connes-Chamseddine double.

Companion to Compatibility/Compatibility/NCG/Doubling.lean sections 6-9.

QUESTION. Doubling.lean section 9 proved the CC double is NON-DEGENERATE: the twisted
off-diagonal conditions are DIFFERENT predicates from the commutator ones. That licenses looking
for an off-diagonal D. It does NOT say the twisted conditions CONSTRAIN anything -- a distinct
predicate can still be satisfied by everything. This computes that.

METHOD. All four conditions are LINEAR in the block and BILINEAR in (a, b), so "forall a b"
reduces to a basis check and each solution set is a SUBSPACE. We compute its codimension.
  codim 0  => the condition is FREE (vacuous).
  codim > 0 => it CONSTRAINS, and every element of a complement is a failing witness, so the
               certificate that the advice asked for comes out of the same computation.

ARITHMETIC AND WHAT IT DOES / DOES NOT PROVE.
  * Every matrix here has INTEGER entries (the generators live in Z[i], and the real model of
    M_4(C) is integral). No floating point anywhere -- a rank is a DISCONTINUOUS function of the
    entries, so the float-with-rounding style of smoothing_gap_m144.sage section A
    (np.linalg.eigvalsh + np.round(.,6)) would silently merge a near-dependency and report a
    codimension that does not exist, and the failure would look like a clean answer.
  * We compute rank over F_p for several large primes. For an integer matrix M,
        rank_{F_p}(M) <= rank_Q(M)   for every p.
    So codim measured mod p is a RIGOROUS LOWER BOUND on the true codimension. In particular
    "codim_p > 0" PROVES the condition is not free. That is the direction that decides the
    question.
  * The exact VALUE is equal to rank_Q for all but finitely many p; agreement across several
    independent large primes is strong evidence, not proof. It is labelled as such below. The
    binding certificate is Lean: step 3 lifts a specific witness and a specific failing witness,
    both exactly checkable.

Carrier: HFBlock = M_4(C) as a 32-dim R-space; a block is an R-linear endomorphism, so each
unknown lives in a 32*32 = 1024-dim R-space.
"""

import numpy as np
import sys

N, DIM, END = 4, 32, 1024

# --------------------------------------------------------------- exact Gaussian integers
# A complex matrix is an int64 array of shape (n, n, 2):  entry = A[...,0] + i*A[...,1].

def cmul(A, B):
    Ar, Ai, Br, Bi = A[..., 0], A[..., 1], B[..., 0], B[..., 1]
    return np.stack([Ar @ Br - Ai @ Bi, Ar @ Bi + Ai @ Br], axis=-1)

def cz(n):
    return np.zeros((n, n, 2), dtype=np.int64)

def cid(n):
    M = cz(n)
    for i in range(n):
        M[i, i, 0] = 1
    return M

# --------------------------------------------------------------- the embeddings (from the Lean)

def weakMat(lam, Q):                       # weakMat lam Q, Lean WeakColour.lean:158
    M = cz(N)
    M[0, 0], M[0, 1] = Q[0, 0], Q[0, 1]
    M[1, 0], M[1, 1] = Q[1, 0], Q[1, 1]
    M[2, 2] = lam
    M[3, 3] = np.array([lam[0], -lam[1]])  # star lam
    return M

def colourMat(lam, m3):                    # colourMat lam m, Lean WeakColour.lean:165
    M = cz(N)
    M[0, 0] = lam
    M[1:4, 1:4] = m3
    return M

ONE, IMU = np.array([1, 0]), np.array([0, 1])
q1 = cid(2)
qI = cz(2); qI[0, 0] = IMU;  qI[1, 1] = -IMU          # !![I,0; 0,-I]
qJ = cz(2); qJ[0, 1] = ONE;  qJ[1, 0] = -ONE          # !![0,1; -1,0]
qK = cz(2); qK[0, 1] = IMU;  qK[1, 0] = IMU           # !![0,I; I,0]

# CHECK 0 -- the relations the tree's `quatBasis` asserts (c1=-1, c2=0, c3=-1).
assert np.array_equal(cmul(qI, qI), -q1) and np.array_equal(cmul(qJ, qJ), -q1), "i^2=j^2=-1"
assert np.array_equal(cmul(qI, qJ), qK) and np.array_equal(cmul(qJ, qI), -qK), "ij=k, ji=-k"

weak_gens = [weakMat(u, cz(2)) for u in (ONE, IMU)] + \
            [weakMat(np.array([0, 0]), q) for q in (q1, qI, qJ, qK)]

e3 = []
for i in range(3):
    for j in range(3):
        for u in (ONE, IMU):
            M = cz(3); M[i, j] = u; e3.append(M)
colour_gens = [colourMat(u, cz(3)) for u in (ONE, IMU)] + \
              [colourMat(np.array([0, 0]), m) for m in e3]

# --------------------------------------------------------------- real 32-dim model

def realbasis():
    B = []
    for i in range(N):
        for j in range(N):
            for u in range(2):
                M = cz(N); M[i, j, u] = 1; B.append(M)
    return B

BASIS = realbasis()

def Lam(m):                                 # x |-> m*x
    return np.array([cmul(m, b).reshape(DIM) for b in BASIS], dtype=np.int64).T

def Rho(m):                                 # x |-> x*m
    return np.array([cmul(b, m).reshape(DIM) for b in BASIS], dtype=np.int64).T

# --------------------------------------------------------------- mod-p linear algebra

def rref(A, p):
    """Row-reduce A (m,n) mod p in place; return (A, pivot columns)."""
    A = A % p
    m, n = A.shape
    piv, r = [], 0
    for c in range(n):
        if r >= m:
            break
        nz = np.nonzero(A[r:, c])[0]
        if nz.size == 0:
            continue
        k = r + nz[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        col = A[:, c].copy(); col[r] = 0
        nzr = np.nonzero(col)[0]
        if nzr.size:
            A[nzr] = (A[nzr] - np.outer(col[nzr], A[r])) % p
        piv.append(c); r += 1
    return A, piv

def nullspace(A, p):
    """Basis (rows) of {x : A x = 0} mod p, for A of shape (m,n)."""
    R, piv = rref(A.copy(), p)
    n = A.shape[1]
    free = [c for c in range(n) if c not in set(piv)]
    out = np.zeros((len(free), n), dtype=np.int64)
    for t, f in enumerate(free):
        out[t, f] = 1
        for r, c in enumerate(piv):
            out[t, c] = (-R[r, f]) % p
    return out

def applyop(V, L, R, p):
    """Rows of V are flattened 32x32 X. Return rows of  X*R - L*X."""
    d = V.shape[0]
    X = V.reshape(d, DIM, DIM)
    return ((X @ R - L[None, :, :] @ X) % p).reshape(d, END)

def opmatrix(L, R, p):
    """Matrix M with  op(x) = x @ M  in the row-vector convention."""
    return applyop(np.eye(END, dtype=np.int64), L, R, p)

# --------------------------------------------------------------- the four conditions
# Transcribed from Doubling.lean. `X*g` is composition X o g = RIGHT mult by g's matrix;
# `f*X` is LEFT mult by f's matrix.
#   (1,1) IsOrderOne   A : inner A*L_a - L_a*A     outer S*R'_b - R'_b*S
#   (1,2) IsTwistOne12 B : inner B*R_a - L_a*B     outer S*L'_b - R'_b*S
#   (2,1) IsTwistOne21 C : inner C*L_a - R_a*C     outer S*R'_b - L'_b*S
#   (2,2) IsOrderOneOp D : inner D*R_a - R_a*D     outer S*L'_b - L'_b*S

def constraints(p, inner, outer, LA, RA, LB, RB):
    """Matrix C with  {X satisfies the condition} <=> vec(X) @ C == 0."""
    NA, NB = len(LA), len(LB)
    Bas = np.eye(END, dtype=np.int64)                       # rows span the current subspace
    for j in range(NB):
        Lb, Rb = outer(j, LB, RB)
        Out = applyop(Bas, Lb, Rb, p)
        c = nullspace(Out.T % p, p)                         # coefficient vectors killing Out
        if c.shape[0] == 0:
            Bas = np.zeros((0, END), dtype=np.int64); break
        Bas = (c @ Bas) % p
    dW = Bas.shape[0]
    if dW == END:
        return None                                         # outer imposed nothing
    Nperp = nullspace(Bas, p) if dW else np.eye(END, dtype=np.int64)   # rows span W-perp
    if Nperp.shape[0] == 0:
        return None
    cols = []
    for k in range(NA):
        La, Ra = inner(k, LA, RA)
        cols.append((opmatrix(La, Ra, p) @ Nperp.T) % p)
    return np.concatenate(cols, axis=1) % p

def solve(p, inner, outer, LA, RA, LB, RB):
    C = constraints(p, inner, outer, LA, RA, LB, RB)
    if C is None:
        return END
    return nullspace(C.T % p, p).shape[0]

CONDS = [
    ("(1,1) IsOrderOne  ", lambda k, L, R: (L[k], L[k]), lambda j, L, R: (R[j], R[j])),
    ("(1,2) IsTwistOne12", lambda k, L, R: (L[k], R[k]), lambda j, L, R: (R[j], L[j])),
    ("(2,1) IsTwistOne21", lambda k, L, R: (R[k], L[k]), lambda j, L, R: (L[j], R[j])),
    ("(2,2) IsOrderOneOp", lambda k, L, R: (R[k], R[k]), lambda j, L, R: (L[j], L[j])),
]

def main():
    LA = [Lam(m) for m in weak_gens];   RA = [Rho(m) for m in weak_gens]
    LB = [Lam(m) for m in colour_gens]; RB = [Rho(m) for m in colour_gens]

    # CHECK 1/2 -- must reproduce the PROVED Lean theorems.
    P0 = (1 << 31) - 1
    dw = len(rref(np.array([m.reshape(DIM) for m in weak_gens]) % P0, P0)[1])
    dc = len(rref(np.array([m.reshape(DIM) for m in colour_gens]) % P0, P0)[1])
    print("CHECK  dim range(piWeak)   = %2d   (Lean finrank_range_piWeak   =  6)" % dw)
    print("CHECK  dim range(piColour) = %2d   (Lean finrank_range_piColour = 20)" % dc)
    assert (dw, dc) == (6, 20), "range dimensions disagree with the Lean theorems"

    primes = [(1 << 31) - 1, 2147483629, 2147483587]
    print("\n" + "=" * 78)
    print("Codimension in End_R(M_4(C)), dim = %d   [primes: %s]" % (END, primes))
    print("=" * 78)
    table = {}
    for name, inner, outer in CONDS:
        dims = [solve(p, inner, outer, LA, RA, LB, RB) for p in primes]
        d = dims[0]
        agree = "agree" if len(set(dims)) == 1 else "DISAGREE %s" % dims
        table[name] = (d, END - d)
        print("%s   dim = %5d   codim = %5d   %-14s  [%s]"
              % (name, d, END - d, "FREE (vacuous)" if END - d == 0 else "CONSTRAINS", agree))
        sys.stdout.flush()

    # ------------------------------------------------ cross-checks against proved Lean theorems
    print("\n" + "=" * 78)
    print("CROSS-CHECKS against proved Lean theorems")
    print("=" * 78)
    p = primes[0]
    inner11, outer11 = CONDS[0][1], CONDS[0][2]
    Ms_in = [opmatrix(*inner11(k, LA, RA), p) for k in range(len(LA))]
    Ms_out = [opmatrix(*outer11(j, LB, RB), p) for j in range(len(LB))]
    ok = 0
    for d in BASIS:                                   # the 32 left multiplications L_d
        v = Lam(d).reshape(END) % p
        if all(not np.any((v @ Mi % p) @ Mo % p) for Mi in Ms_in for Mo in Ms_out):
            ok += 1
    print("isOrderOne_of_leftMul  : %2d/32 left multiplications satisfy (1,1)  [expect 32/32]" % ok)
    assert ok == 32, "left multiplications must satisfy order-one"

    c11 = table["(1,1) IsOrderOne  "][1]
    print("not_isOrderOne_witness : (1,1) codim = %d must be > 0  [order-one is FAILABLE]" % c11)
    assert c11 > 0, "order-one must not be free"
    # ---------------------------------------------- IS THE SOLUTION SPACE TRIVIAL?
    # The advice's sharpest worry: "free for some class larger than left multiplications that
    # happens to contain my new D." A codimension answers "does it constrain"; this answers
    # "does it constrain the thing I would actually build".
    print("\n" + "=" * 78)
    print("DISCRIMINATING POWER -- how much of the solution space is trivial?")
    print("=" * 78)
    SL = np.array([Lam(d).reshape(END) for d in BASIS], dtype=np.int64) % p   # span of left mults
    SR = np.array([Rho(d).reshape(END) for d in BASIS], dtype=np.int64) % p   # span of right mults
    print("%-20s %8s %8s %8s %8s" % ("condition", "soldim", "cap L", "cap R", "cap L+R"))
    SLR = np.concatenate([SL, SR], axis=0) % p
    for name, inner, outer in CONDS:
        C = constraints(p, inner, outer, LA, RA, LB, RB)
        dsol = nullspace(C.T % p, p).shape[0]
        # dim of the intersection AS A SPACE OF OPERATORS: subtract the redundancy among the
        # spanning vectors (L_1 = R_1 = id, so SLR has a 1-dim kernel).
        def cap(S):
            return (nullspace(((S @ C) % p).T % p, p).shape[0]
                    - nullspace(S.T % p, p).shape[0])
        dl, dr, dlr = cap(SL), cap(SR), cap(SLR)
        print("%-20s %8d %8d %8d %8d" % (name, dsol, dl, dr, dlr))
        sys.stdout.flush()
    print("\nspan L = 32, span R = 32, span(L u R) = %d (the identity is shared)."
          % (SLR.shape[0] - nullspace(SLR.T % p, p).shape[0]))
    print("Columns are dimensions of SPACES OF OPERATORS, redundancy already removed.")
    print("\ndone.")

if __name__ == "__main__":
    main()
