"""Signature of the trace form on the twisted-Dirac solution spaces.

Closes the soft spot: "nonzero != indefinite". `ncg_grading_forced.py` showed the quadratic map
x |-> x^2 is identically zero on the diag(g,g) space and not on diag(g,-g). NOT being null is
weaker than being INDEFINITE -- indefinite needs BOTH signs. The claim "pseudo-unitarity is forced"
rests on that, so it is computed here rather than assumed.

Form: G[i][j] = tr(e_i o e_j), the trace form of the composition of the operators, on the exact
Q-basis of each solution space. Integer entries. Signature computed EXACTLY by symmetric
(congruence) elimination over Q -- Sylvester's law -- never by floating-point eigenvalues, since a
signature is a discontinuous function of the entries.
"""
import numpy as np, sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ncg_twist_codimension import (DIM,END,Lam,Rho,nullspace,rref,weak_gens,colour_gens,constraints,CONDS)
from ncg_dirac_intersect import chirality, gram, opmatrix_from_fn, P

def ratrec(a,p):
    bound=int((p//2)**0.5); r0,r1,s0,s1=p,a%p,0,1
    while r1>bound:
        q=r0//r1; r0,r1=r1,r0-q*r1; s0,s1=s1,s0-q*s1
    if s1==0 or abs(s1)>bound: return None
    return (r1 if s1>0 else -r1, abs(s1))

def lift(w,p):
    from math import gcd
    ps=[ratrec(int(x),p) for x in w]
    if any(t is None for t in ps): return None
    den=1
    for _,d in ps: den=den*d//gcd(den,d)
    v=[n*(den//d) for n,d in ps]
    g=0
    for x in v: g=gcd(g,abs(x))
    return np.array([x//g for x in v],dtype=np.int64) if g else None

def signature(Gint):
    """Exact (pos, neg, zero) by symmetric congruence elimination over Q."""
    n=len(Gint)
    M=[[Fraction(int(Gint[i][j])) for j in range(n)] for i in range(n)]
    pos=neg=zer=0
    while M:
        n=len(M)
        d=next((i for i in range(n) if M[i][i]!=0), None)
        if d is None:
            f=None
            for i in range(n):
                for j in range(i+1,n):
                    if M[i][j]!=0: f=(i,j); break
                if f: break
            if f is None:
                zer+=n; break
            i,j=f
            M[0],M[i]=M[i],M[0]
            for r in M: r[0],r[i]=r[i],r[0]
            j = 0 if j==i else (i if j==0 else j)
            M[1],M[j]=M[j],M[1]
            for r in M: r[1],r[j]=r[j],r[1]
            for k in range(n): M[0][k]+=M[1][k]          # hyperbolic pair -> nonzero diagonal
            for r in M: r[0]+=r[1]
            continue
        M[0],M[d]=M[d],M[0]
        for r in M: r[0],r[d]=r[d],r[0]
        p0=M[0][0]
        if p0>0: pos+=1
        else: neg+=1
        M=[[M[i][j]-M[i][0]*M[0][j]/p0 for j in range(1,n)] for i in range(1,n)]
    return pos,neg,zer

LA=[Lam(m) for m in weak_gens]; RA=[Rho(m) for m in weak_gens]
LB=[Lam(m) for m in colour_gens]; RB=[Rho(m) for m in colour_gens]
Gam=Lam(chirality()); Gr,Gi=gram()
T    = opmatrix_from_fn(lambda X: X.T, P)
M_sa = opmatrix_from_fn(lambda X: X.T@Gi - Gi@X.T, P)
C12  = constraints(P, CONDS[1][1], CONDS[1][2], LA,RA,LB,RB)
C21  = constraints(P, CONDS[2][1], CONDS[2][2], LA,RA,LB,RB)
TC21 = (T @ (C21 % P)) % P

for lbl,sgn in (("diag(g, g)",+1), ("diag(g,-g)",-1)):
    Modd = opmatrix_from_fn(lambda X: Gam@X + sgn*(X@Gam), P)
    basis = nullspace(np.concatenate([C12%P,TC21%P,M_sa%P,Modd%P],axis=1).T % P, P)
    E=[lift(basis[t],P).reshape(DIM,DIM) for t in range(basis.shape[0])]
    n=len(E)
    G=np.array([[int(np.trace(E[i]@E[j])) for j in range(n)] for i in range(n)],dtype=np.int64)
    assert np.array_equal(G,G.T), "trace form must be symmetric"
    pos,neg,zer=signature(G)
    print(f"\n{lbl}  dim {n}")
    print(f"  trace form identically zero : {not np.any(G)}")
    print(f"  SIGNATURE  (+{pos}, -{neg}, 0:{zer})   rank {pos+neg}")
    if pos and neg: print("  ==> INDEFINITE. A Krein/pseudo-unitary structure is FORCED, not imported.")
    elif not np.any(G): print("  ==> TOTALLY NULL. Not a bad metric -- NO metric.")
    else: print("  ==> DEFINITE (one sign only). Pseudo-unitarity would NOT be forced.")
