"""Precheck for `Compatibility/Compatibility/NCG/PatiSalamCut.lean` (2026-10-18): the two Chamseddine–Connes cuts on OUR carrier and D(Y).

Run: Atlas/.venv/bin/python Formalization/computations/ncg_pati_salam_cut.py   (~5 s, < 1 GB; numpy + scipy)

Carrier HFGen = M4(C) x M4(C) (copy 1 = particles, rows ↑L ↓L ↑R ↓R / cols lepton c1 c2 c3;
copy 2 = swapJ-transpose). pi(a) = (L w(a), L c(a)), pi°(b) = J pi(b*) J^-1 = (R c(b), R w(b)).
Gamma_m = (L chi, -R chi). Order-one B(a,b) := [[D, pi(a)], pi°(b)].

PREDICTIONS (written before running):
 P1 grading cut: {a in M2(H)+M4(C) : [pi(a), Gamma_m] = 0} has real dim 40 = span pi_PS(A_PS).
 P2 D = diracCCM (Y_e = Y_R = 1): V(D) := {a in A_PS : B(a,A_F) = 0 = B(A_F,a)} has dim 28
    (= H_L + H_R + C + M3, the left-right algebra A_LR); the diagonal B(u,u) has no nonzero zero
    on V/A_F (dim 4), so every order-one subspace between A_F and A_PS is A_F.
 P3 generic D(Y): same as P2 (28, then A_F).
 P4 T alone (Y_R only): V = 40 (T sees nothing relative to A_F); unsure whether the diagonal alone
    cuts all of A_PS/A_F (dim 16) -- report the zero set.
 P5 S alone (Y_e only): V = 28 and B vanishes on V x V, i.e. S selects A_LR, not A_F.
 P6 LH witness (nu_L <-> nubar_L): fails order-one on A_F (known), passes on the mirror algebra
    {q_L = diag(l, lbar), q_R in H, c = diag(l, m3)}.
"""
import numpy as np

rng = np.random.default_rng(0)
N = 4


def E(i, j):
    m = np.zeros((N, N), complex); m[i, j] = 1; return m


# ---- operators on HFGen as 32x32 complex matrices; coordinate = copy*16 + 4*row + col
def op(f):
    cols = []
    for k in range(32):
        v = np.zeros(32, complex); v[k] = 1
        x, y = v[:16].reshape(N, N), v[16:].reshape(N, N)
        X, Y = f(x, y)
        cols.append(np.concatenate([X.ravel(), Y.ravel()]))
    return np.array(cols).T


def pi(w, c):
    return op(lambda x, y: (w @ x, c @ y))


def pio(w, c):                      # pi°(b) for b with weak part w, colour part c
    return op(lambda x, y: (x @ c, y @ w))


def comm(A, B):
    return A @ B - B @ A


def B1(D, pa, pob):
    return comm(comm(D, pa), pob)


# ---- quaternions as 2x2 complex, real basis
qs = [np.eye(2, dtype=complex), np.diag([1j, -1j]), np.array([[0, 1], [-1, 0]], complex),
      np.array([[0, 1j], [1j, 0]])]


def blk(A, Bm):
    M = np.zeros((N, N), complex); M[:2, :2] = A; M[2:, 2:] = Bm; return M


# A_PS real basis: (w, c) pairs, 40 elements
PS = [(blk(q, np.zeros((2, 2))), np.zeros((N, N))) for q in qs] + \
     [(blk(np.zeros((2, 2)), q), np.zeros((N, N))) for q in qs] + \
     [(np.zeros((N, N)), u * E(i, j)) for i in range(N) for j in range(N) for u in (1, 1j)]

# A_F real basis (24): lambda in C, q in H, m3 in M3(C)
F = []
for u in (1, 1j):
    F.append((blk(np.zeros((2, 2)), np.diag([u, np.conj(u)])), u * E(0, 0)))
for q in qs:
    F.append((blk(q, np.zeros((2, 2))), np.zeros((N, N))))
for i in range(1, N):
    for j in range(1, N):
        for u in (1, 1j):
            F.append((np.zeros((N, N)), u * E(i, j)))

# M2(H) on rows: quaternionic 2x2 = 4x4 complex with blocks in H (16 real) ; M4(C) colour (32)
CC = []
for a in range(2):
    for b in range(2):
        for q in qs:
            w = np.zeros((N, N), complex); w[2*a:2*a+2, 2*b:2*b+2] = q
            CC.append((w, np.zeros((N, N))))
CC += [(np.zeros((N, N)), u * E(i, j)) for i in range(N) for j in range(N) for u in (1, 1j)]

chi = np.diag([-1, -1, 1, 1]).astype(complex)           # weak chirality (sign immaterial for the cut)
Gm = op(lambda x, y: (chi @ x, -(y @ chi)))


def real_null(rows):
    """rows: list of complex arrays, each linear in the real coefficient vector -> nullspace."""
    M = np.array(rows)                                   # (n_coef, ...)
    M = M.reshape(M.shape[0], -1).T
    M = np.concatenate([M.real, M.imag])
    _, s, Vh = np.linalg.svd(M, full_matrices=False)
    rank = int((s > 1e-9 * max(s[0], 1)).sum())
    return Vh[rank:], rank


# ---------------- P1 grading cut
ns, r = real_null([comm(pi(w, c), Gm) for w, c in CC])
print(f"P1 grading commutant in M2(H)+M4(C): dim {ns.shape[0]} (of {len(CC)})")
# is it span pi_PS? compare spans of operators
ops_ns = [sum(v[k] * pi(*CC[k]) for k in range(len(CC))) for v in ns]
ps_ops = [pi(w, c) for w, c in PS]
def span_rank(ops):
    M = np.array([o.ravel() for o in ops]); M = np.concatenate([M.real, M.imag], 1)
    return np.linalg.matrix_rank(M, tol=1e-9)
print("   rank PS", span_rank(ps_ops), " rank ns", span_rank(ops_ns), " rank union", span_rank(ps_ops + ops_ns))


# ---------------- D(Y): built by hand, cross-checked against the frozen basis
def dirac(yn=0, ye=0, yu=0, yd=0, yR=0):
    P = E(0, 0); Q = np.eye(N) - P
    def Yw(a, b):                                       # [[0, M],[M^H, 0]] on (L, R), M = diag(a, b)
        M = np.diag([a, b]); W = np.zeros((N, N), complex); W[:2, 2:] = M; W[2:, :2] = M.conj().T; return W
    Yl, Yq = Yw(yn, ye), Yw(yu, yd)
    return op(lambda x, y: (Yl @ x @ P + Yq @ x @ Q + yR * (E(2, 0) @ y @ E(2, 0)),
                            P @ y @ Yl + Q @ y @ Yq + np.conj(yR) * (E(0, 2) @ x @ E(0, 2))))
# antiparticle Yukawa from JD = DJ: (Yw y^H P)^H = P y Yw (Yw Hermitian); matches yukawaEBar.

from pathlib import Path
frozen = np.load(Path(__file__).resolve().parents[1] / "model" / "spectral" / "admissible_basis_ccm.npz")["operators"].astype(float)
def to_complex(R):
    assert np.allclose(R[0::2, 0::2], R[1::2, 1::2]) and np.allclose(R[1::2, 0::2], -R[0::2, 1::2]), "not C-linear"
    return R[0::2, 0::2] + 1j * R[1::2, 0::2]
Fz = [to_complex(R) for R in frozen]
mine = [dirac(**{k: u}) for k in ("yn", "yu", "ye", "yd", "yR") for u in (1, 1j)]
print("D(Y) cross-check: rank frozen", span_rank(Fz), " rank mine", span_rank(mine), " rank union", span_rank(Fz + mine))

pF = [pi(w, c) for w, c in F]; poF = [pio(w, c) for w, c in F]
pPS = [pi(w, c) for w, c in PS]; poPS = [pio(w, c) for w, c in PS]

def order_one_on(D, A):
    pa = [pi(w, c) for w, c in A]; po = [pio(w, c) for w, c in A]
    return max(np.abs(B1(D, x, y)).max() for x in pa for y in po)

def V_of(D):
    rows = []
    for k in range(len(PS)):
        blocks = [B1(D, pPS[k], y) for y in poF] + [B1(D, x, poPS[k]) for x in pF]
        rows.append(np.array(blocks))
    ns, _ = real_null(rows)
    return ns

def diag_zero_set(D, ns):
    """Quotient V/A_F; minimise ||B(u,u)||^2/||u||^4 over u in a complement of A_F inside V."""
    # coordinates of A_F inside PS basis
    AF = []
    for w, c in F:
        AF.append(np.linalg.lstsq(np.array([np.concatenate([a.ravel(), b.ravel()]) for a, b in PS]).T.astype(complex),
                                  np.concatenate([w.ravel(), c.ravel()]), rcond=None)[0].real)
    AF = np.array(AF)
    # complement of span(AF) within span(ns)
    Pv = ns.T @ ns
    Qa, _ = np.linalg.qr(AF.T)
    C = Pv - Qa @ (Qa.T @ Pv)
    U, s, _ = np.linalg.svd(C)
    comp = U[:, s > 1e-8].T
    if comp.shape[0] == 0:
        return 0, None
    def Bu(x):
        v = comp.T @ x
        pa = sum(v[k] * pPS[k] for k in range(len(PS))); po = sum(v[k] * poPS[k] for k in range(len(PS)))
        return np.linalg.norm(B1(D, pa, po))**2 / np.dot(x, x)**2
    from scipy.optimize import minimize
    best = np.inf
    for _ in range(60):
        x0 = rng.normal(size=comp.shape[0])
        res = minimize(Bu, x0, method="BFGS")
        best = min(best, res.fun)
    # also check: does B vanish identically on V x V?
    return comp.shape[0], best

cases = {
    "diracCCM (Ye=YR=1)": dirac(ye=1, yR=1),
    "generic D(Y)": dirac(*(rng.normal(size=5) + 1j * rng.normal(size=5))),
    "T alone (YR)": dirac(yR=1),
    "S alone (Ye)": dirac(ye=1),
    "S generic, no T": dirac(*(rng.normal(size=4) + 1j * rng.normal(size=4)), yR=0),
}
for name, D in cases.items():
    ns = V_of(D)
    k, best = diag_zero_set(D, ns)
    on_V = None
    print(f"{name:22s} order-one on A_F: {order_one_on(D, F):.1e} | dim V = {ns.shape[0]} | "
          f"dim V/A_F = {k} | min ||B(u,u)||^2/|u|^4 on V/A_F = {best if best is None else f'{best:.2e}'}")

# P5 detail: does B vanish on all of V x V for S alone?  (A_LR test)
D = dirac(ye=1)
ALR = [(w, c) for w, c in PS[:8]] + [(np.zeros((N, N)), u * E(0, 0)) for u in (1, 1j)] + \
      [(np.zeros((N, N)), u * E(i, j)) for i in range(1, N) for j in range(1, N) for u in (1, 1j)]
print("S alone, order-one on A_LR = H_L+H_R+C+M3:", f"{order_one_on(D, ALR):.1e}",
      "| with T added:", f"{order_one_on(dirac(ye=1, yR=1), ALR):.1e}")

# P6 LH witness and the mirror algebra
DLH = op(lambda x, y: (E(0, 0) @ y @ E(0, 0), E(0, 0) @ x @ E(0, 0)))
Fm = []
for u in (1, 1j):
    Fm.append((blk(np.diag([u, np.conj(u)]), np.zeros((2, 2))), u * E(0, 0)))
for q in qs:
    Fm.append((blk(np.zeros((2, 2)), q), np.zeros((N, N))))
Fm += [(np.zeros((N, N)), u * E(i, j)) for i in range(1, N) for j in range(1, N) for u in (1, 1j)]
print("LH witness: order-one on A_F", f"{order_one_on(DLH, F):.1e}", "| on mirror A_F'", f"{order_one_on(DLH, Fm):.1e}")
print("T (nu_R):   order-one on A_F", f"{order_one_on(dirac(yR=1), F):.1e}", "| on mirror A_F'", f"{order_one_on(dirac(yR=1), Fm):.1e}")
