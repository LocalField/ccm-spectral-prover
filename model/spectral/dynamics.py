"""Dynamics of the product triple fuzzy (0,4) × F.

Configuration:  D_A = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ
    ∇_μ = X_μ + J X_μ J⁻¹,  X_μ = Σ x_{μk} Xₖ   anti-Hermitian, in the carrier L(M_N) ⊗ π_F(A_F); this absorbs
                                                the base matrices (ad(L)⊗1 = X + JXJ⁻¹ with X = L(L)⊗1)
    Φ   = 1 ⊗ D_F(θ) + h + J h J⁻¹,  h = Σ y_k H_k   Hermitian, in L(M_N) ⊗ Ω¹_{D_F(θ)} (the M_N-valued Higgs)
Action:  S = Tr D_A⁴ + g Tr D_A² = 4[Tr M² + YM + HK] + 4g Tr M,  M = −Σ∇² + Φ² (exact), all on M ⊗ F.

Coordinates x, y are real and orthonormal (Frobenius) in each field space, so they are the natural variables
for gradient flow and for HMC.

Ensembles. The runs in this file, G2b–G2f (the function names), sample the complex model, FuzzyProduct(N): x over its
complexified gauge algebra (59 physical directions per μ at N = 2) and y over its complex Higgs carrier (8N²).
    G2b  coupling scan at N = 2, in the coordinates of X          G2e  ordered against disordered starts
    G2c  the same in physical coordinates, N = 2 and 3            G2f  the G2e protocol at N = 4
    G2d  the Higgs window extended, and a frozen-gauge null model
The real form (FuzzyProduct(N, real=True): 12N² + N per μ, Higgs 4N²) is a different ensemble; its scan is `scan_real.py`.

Run, from model/:  ../.venv/bin/python -m spectral.dynamics        (checks)
                   ../.venv/bin/python -m spectral.dynamics hmc    (ensemble)
"""
import math
import sys
from pathlib import Path

import numpy as np
import torch

from . import fuzzy, recurrence, triple
from .fuzzy import CT


def real_span_basis(ops, tol=1e-10, method="svd"):
    """A Frobenius-orthonormal basis (over ℝ) of the real span of complex operators.
    method="gram" (for N ≥ 4): eigendecompose the k×k real Gram matrix Re Tr(AᵢᴴAⱼ) instead of SVD-ing the
    k × 2n² matrix. That takes far less memory and time when n² ≫ k, and spans the same space."""
    X = ops.reshape(len(ops), -1)
    n = X.shape[1]
    if method == "gram":
        G = (X.conj() @ X.T).real                        # Re⟨Aᵢ, Aⱼ⟩, k × k
        w, V = torch.linalg.eigh(0.5 * (G + G.T))
        keep = w > tol * w.max()
        C = (V[:, keep] / w[keep].sqrt()).T.to(X.dtype)  # rows give orthonormal combinations
        return (C @ X).to(CT).reshape(-1, *ops.shape[1:])
    R = torch.cat([X.real, X.imag], 1)
    _, s, Vh = torch.linalg.svd(R, full_matrices=False)
    V = Vh[s > tol * s[0]]
    return (V[:, :n] + 1j * V[:, n:]).to(CT).reshape(-1, *ops.shape[1:])


class ProductConfig:
    """Field spaces and the action for fuzzy (0,4) × F at matrix size N, with Yukawas θ."""

    def __init__(self, P: fuzzy.FuzzyProduct, theta: torch.Tensor, physical: bool = True, basis_method: str = "svd"):
        """physical=True (the default): ∇_μ is parametrised directly by an orthonormal basis of the image
        {X + JXJ⁻¹}, which drops the central-u(1) direction with X + JXJ⁻¹ = 0. The action does not see that
        direction, and HMC random-walks along it. physical=False gives G2b's X-coordinates."""
        self.P = P
        self.theta = theta.detach()
        self.physical = physical
        rsb = lambda ops: real_span_basis(ops, method=basis_method)   # "gram" for N ≥ 4 (same span; memory)
        carrier = P.carrier_basis()
        self.Xb = rsb(torch.stack([0.5 * (x - x.conj().T) for x in carrier]))
        del carrier
        if physical:
            self.Xb = rsb(torch.stack([x + P.J_conj(x, P.U_MF) for x in self.Xb]))
        DF = P.D_F(self.theta)
        om = torch.stack([P.piF[i] @ (DF @ P.piF[j] - P.piF[j] @ DF) for i in range(len(P.piF)) for j in range(len(P.piF))])
        units = []
        for i in range(P.N):
            for j in range(P.N):
                for u in ((1,) if getattr(P, "real", False) else (1, 1j)):
                    m = torch.zeros(P.N, P.N, dtype=CT)
                    m[i, j] = u
                    units.append(m)
        om_b = real_span_basis(om)
        higgs = torch.stack([torch.kron(P.L(m), w) for m in units for w in om_b])
        self.Hb = rsb(torch.stack([0.5 * (x + x.conj().T) for x in higgs]))

    @property
    def dims(self):
        return 4 * len(self.Xb), len(self.Hb)

    def fields(self, x, y, theta=None):
        """(∇_μ list, Φ) from real coordinates x (4, n_X) and y (n_H)."""
        P = self.P
        theta = self.theta if theta is None else theta
        nab = []
        for mu in range(4):
            X = torch.einsum("k,kab->ab", x[mu].to(CT), self.Xb)
            nab.append(X if self.physical else X + P.J_conj(X, P.U_MF))
        h = torch.einsum("k,kab->ab", y.to(CT), self.Hb)
        Phi = torch.kron(P.IM, P.D_F(theta)) + h + P.J_conj(h, P.U_MF)
        return nab, Phi

    @staticmethod
    def action(nab, Phi, g):
        """S = Tr D⁴ + g Tr D² through the exact sector identity (dim V = 4)."""
        M = -sum(n @ n for n in nab) + Phi @ Phi
        sq = lambda A: (A * A.conj()).real.sum()            # ‖A‖²_F, smooth at A = 0 (‖·‖² via matrix_norm is not)
        ym = sum(sq(nab[m] @ nab[k] - nab[k] @ nab[m]) for m in range(4) for k in range(m + 1, 4))
        hk = sum(sq(n @ Phi - Phi @ n) for n in nab)
        trM = torch.trace(M).real
        return 4 * (torch.trace(M @ M).real + ym + hk) + 4 * g * trM, {"YM": ym, "HK": hk, "TrM": trM}


class FastFields:
    """ProductConfig's constant pieces on a device and dtype, for mixed-precision HMC (complex64 is much
    faster than complex128 on consumer GPUs)."""

    def __init__(self, C: ProductConfig, device="cuda", ctype=torch.complex64):
        self.device, self.ctype = device, ctype
        self.rt = torch.float32 if ctype == torch.complex64 else torch.float64
        mv = lambda t: t.to(device=device, dtype=ctype)
        self.Xb, self.Hb, self.U = mv(C.Xb), mv(C.Hb), mv(C.P.U_MF)
        self.Phi0 = mv(torch.kron(C.P.IM, C.P.D_F(C.theta)))
        self.gamma, self.gamma_B = mv(C.P.gamma), mv(C.P.gamma_B)
        self.physical = C.physical
        self.dims = C.dims

    def fields(self, x, y):
        x, y = x.to(self.device, self.rt), y.to(self.device, self.rt)
        J = lambda A: self.U @ A.conj() @ self.U.conj().T
        nab = []
        for mu in range(4):
            X = torch.einsum("k,kab->ab", x[mu].to(self.ctype), self.Xb)
            nab.append(X if self.physical else X + J(X))
        h = torch.einsum("k,kab->ab", y.to(self.ctype), self.Hb)
        return nab, self.Phi0 + h + J(h)

    def dirac(self, nab, Phi):
        return sum(torch.kron(self.gamma[m], nab[m]) for m in range(4)) + torch.kron(self.gamma_B, Phi)


def yukawa_moduli(theta):
    """(|Y_ν|², |Y_u|², |Y_e|², |Y_d|², |Y_R|²) in the frozen basis order."""
    return (theta.reshape(5, 2) ** 2).sum(1)


def minimise(params, loss_fn, steps=3000, lr=0.02):
    opt = torch.optim.Adam(params, lr=lr)
    for _ in range(steps):
        loss = loss_fn()
        opt.zero_grad()
        loss.backward()
        opt.step()
    with torch.no_grad():
        return float(loss_fn())


def autocorr_time(series, max_lag=200):
    """Integrated autocorrelation time τ = 1 + 2 Σ ρ(t), summed until ρ first goes negative."""
    x = np.asarray(series, float) - np.mean(series)
    v = np.dot(x, x) / len(x)
    if v == 0:
        return 1.0
    tau = 1.0
    for t in range(1, min(max_lag, len(x) // 2)):
        r = np.dot(x[:-t], x[t:]) / (len(x) - t) / v
        if r < 0:
            break
        tau += 2 * r
    return tau


def inertia(nab, dimH):
    """T_μν = −Re Tr(∇_μ∇_ν)/dim H, the moment-of-inertia tensor (a Frobenius Gram matrix, since ∇_μ is
    anti-Hermitian). Under ∇_μ ↦ Σ_ν R_μν ∇_ν it goes to R T Rᵀ, so its sorted eigenvalues are O(4)-invariant
    (Lean: `CCM.Fuzzy.action_rot` is the symmetry). Order parameter for O(4) breaking."""
    X = torch.stack([n.reshape(-1) for n in nab])
    return (X.conj() @ X.T).real / dimH


def gauge_dirac(gamma, nab):
    """The gauge-only Dirac operator Σ γ^μ ⊗ ∇_μ (Φ = 0): the base's spectral order parameter. D_A's own spectrum
    also carries the Yukawa and Majorana masses."""
    return sum(torch.kron(gamma[m], nab[m]) for m in range(4))


def hmc(C: ProductConfig, g, n_therm=300, n_meas=1000, n_leap=20, eps=0.01, target=0.75, seed=0, spectrum_every=10,
        x_fixed=None, q0=None, force: "FastFields | None" = None, energy: "FastFields | None" = None,
        observables: bool = False):
    """HMC on e^{−S(x, y)} (θ fixed). ε adapts toward `target` acceptance during thermalisation only, then freezes.
    x_fixed (G2d null model): the gauge+base fields are held at x_fixed and only the Higgs y is sampled.
    q0: the starting point (default: small random, the 'disordered' start).
    force / energy (mixed precision): leapfrog forces from `force` (e.g. complex64 on the GPU), while the
    accept/reject Hamiltonian and all measurements come from `energy` (e.g. complex128 on the GPU), or from C.
    Precision then only lowers the acceptance rate; it does not bias the measure.
    observables=True also records the sorted eigenvalues of T_μν every trajectory, and at every
    spectrum snapshot the gauge-only spectrum and the configuration q (keys "T", "gauge_spectra", "configs")."""
    nX, nH = C.dims
    gen = torch.Generator().manual_seed(seed)
    dim_q = nH if x_fixed is not None else nX + nH
    q = q0.clone() if q0 is not None else 0.1 * torch.randn(dim_q, generator=gen, dtype=torch.float64)

    def split(q):
        if x_fixed is not None:
            return x_fixed, q
        return q[:nX].reshape(4, -1), q[nX:]

    E = energy if energy is not None else C

    def S_and_grad(q):
        F = force if force is not None else C
        dev, rt = (force.device, force.rt) if force is not None else ("cpu", torch.float64)
        qd = q.detach().to(dev, rt).requires_grad_(True)
        s = ProductConfig.action(*F.fields(*split_on(qd, dev, rt)), g)[0]
        gr, = torch.autograd.grad(s, qd)
        return float(s), gr.detach().to("cpu", torch.float64)

    def split_on(qd, dev, rt):
        if x_fixed is not None:
            return x_fixed.to(dev, rt), qd
        return qd[:nX].reshape(4, -1), qd[nX:]

    def S_exact(q):
        with torch.no_grad():
            return float(ProductConfig.action(*E.fields(*split(q)), g)[0])

    s0 = S_exact(q)
    _, g0 = S_and_grad(q)
    rec = {k: [] for k in ("S", "TrD2", "YM", "HK", "x2", "y2", "acc")}
    spectra, Ts, gspectra, configs = [], [], [], []
    dimH = 128 * C.P.N ** 2
    for traj in range(n_therm + n_meas):
        p = torch.randn(dim_q, generator=gen, dtype=torch.float64)
        H0 = s0 + 0.5 * float(p @ p)
        qn, gn = q.clone(), g0
        pn = p - 0.5 * eps * gn
        for k in range(n_leap):
            qn = qn + eps * pn
            sn, gn = S_and_grad(qn)
            if not math.isfinite(sn):
                break
            pn = pn - (eps if k < n_leap - 1 else 0.5 * eps) * gn
        if math.isfinite(sn):
            sn = S_exact(qn)                                 # exact Hamiltonian for accept/reject
        H1 = sn + 0.5 * float(pn @ pn) if math.isfinite(sn) else float("inf")
        a = min(1.0, math.exp(min(0.0, H0 - H1))) if math.isfinite(H1) else 0.0
        if float(torch.rand(1, generator=gen, dtype=torch.float64)) < a:
            q, s0, g0 = qn, sn, gn
        if traj < n_therm:
            eps *= math.exp(0.1 * (a - target))
            continue
        with torch.no_grad():
            nab, Phi = E.fields(*split(q))
            _, parts = ProductConfig.action(nab, Phi, g)
            x, y = split(q)
            for k, v in (("S", s0), ("TrD2", 4 * float(parts["TrM"])), ("YM", float(parts["YM"])), ("HK", float(parts["HK"])),
                         ("x2", float(x.pow(2).sum())), ("y2", float(y.pow(2).sum())), ("acc", a)):
                rec[k].append(v)
            if observables:
                Ts.append(torch.linalg.eigvalsh(inertia(nab, dimH)).flip(0).cpu().numpy())
            if spectrum_every and (traj - n_therm) % spectrum_every == 0:
                Dfull = E.dirac(nab, Phi) if energy is not None else C.P.dirac_fluct(nab, Phi)
                spectra.append(torch.linalg.eigvalsh(Dfull).cpu().numpy())
                if observables:
                    gam = E.gamma if energy is not None else C.P.gamma
                    gspectra.append(torch.linalg.eigvalsh(gauge_dirac(gam, nab)).cpu().numpy())
                    configs.append(q.numpy().copy())
    out = {k: np.array(v) for k, v in rec.items()}
    out["spectra"] = np.array(spectra)
    if observables:
        out["T"], out["gauge_spectra"], out["configs"] = np.array(Ts), np.array(gspectra), np.array(configs)
    out["eps"] = eps
    out["q_final"] = q.numpy()                              # to lengthen a run (τ > 50) from where it stopped
    return out


def run_scan(grid, N, label, n_therm=300, n_meas=1000, gpu=False):
    """A coupling scan in physical coordinates. Reports intensive observables (per dim H) and
    susceptibilities χ = Var / dim H, and saves every series to model/runs/<label>/."""
    from . import identify
    P = fuzzy.FuzzyProduct(N)
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    C = ProductConfig(P, th, physical=True, basis_method="gram" if N >= 4 else "svd")
    fast = dict(force=FastFields(C, "cuda", torch.complex64), energy=FastFields(C, "cuda", torch.complex128)) if gpu else {}
    dimH = 128 * N * N
    out_dir = Path(__file__).resolve().parents[1] / "runs" / label
    out_dir.mkdir(parents=True, exist_ok=True)
    print(f"{label}: N = {N}, dim H = {dimH}, dof = {sum(C.dims)} (∇ {C.dims[0]}, Higgs {C.dims[1]})", flush=True)
    for g in grid:
        r = hmc(C, g, n_therm=n_therm, n_meas=n_meas, **fast)
        np.savez(out_dir / f"g{g:+.2f}.npz", **r)
        line = f"N={N} g={g:+.2f}: acc {r['acc'].mean():.2f} ε {r['eps']:.4f}"
        for k in ("S", "TrD2", "YM", "HK", "x2", "y2"):
            v = r[k]
            line += f" | {k} {v.mean() / dimH:.5g} χ {v.var() / dimH:.4g} τ {autocorr_time(v):.1f}"
        print(line, flush=True)


def run_g2b(grid=(2.0, -0.5, -1.0, -2.0, -4.0, -8.0, -16.0), N=2, out_dir=None):
    """The coupling scan G2b. Prints a summary per g and saves every series.
    (Uses the X-coordinates, physical=False.)"""
    from . import identify
    P = fuzzy.FuzzyProduct(N)
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    C = ProductConfig(P, th, physical=False)
    YR2 = float(yukawa_moduli(th)[4])
    out_dir = Path(out_dir or Path(__file__).resolve().parents[1] / "runs" / "g2b")
    out_dir.mkdir(parents=True, exist_ok=True)
    print(f"G2b: N = {N}, dof = {sum(C.dims)}, θ = teacher 101 (|Y_R|² = {YR2:.4f})", flush=True)
    for g in grid:
        r = hmc(C, g)
        np.savez(out_dir / f"g{g:+.1f}.npz", **r)
        smin = -(g * g / 4) * 512 + 32 * (YR2 + g / 2) ** 2 if g < 0 else None
        def stat(k):
            v = r[k]
            return f"{v.mean():.4g} ± {v.std() * math.sqrt(autocorr_time(v) / len(v)):.2g} (var {v.var():.3g}, τ {autocorr_time(v):.1f})"
        print(f"g = {g:+.1f}: acc {r['acc'].mean():.2f}, ε {r['eps']:.4f} | S {stat('S')}" + (f" [S_min {smin:.1f}]" if smin is not None else "")
              + f" | TrD² {stat('TrD2')} | YM {stat('YM')} | HK {stat('HK')} | ‖x‖² {stat('x2')} | ‖y‖² {stat('y2')}", flush=True)


def main(N=2, g=-2.0):
    P = fuzzy.FuzzyProduct(N)
    dimH = 4 * N * N * 32
    bound = -(g * g / 4) * dimH
    m0 = triple.AdmissibleDirac()
    print(f"N = {N}, g = {g}: dim H = {dimH}; lower bound −(g²/4)·dim H = {bound:.1f}")
    # (2) the Yukawa vacuum: ∇ = 0, h = 0, θ dynamical
    for seed in range(9):
        th = (torch.randn(10, generator=torch.Generator().manual_seed(seed), dtype=torch.float64)).requires_grad_(True)
        def S_yuk():
            DF = P.D_F(th)
            D2 = DF @ DF
            return 4 * N * N * (torch.trace(D2 @ D2).real + g * torch.trace(D2).real)
        s = minimise([th], S_yuk)
        print(f"  Yukawa vacuum, seed {seed}: S = {s:.6f} (bound {bound:.1f});  (|Yν|², |Yu|², |Ye|², |Yd|², |YR|²) = "
              f"{[round(float(v), 5) for v in yukawa_moduli(th.detach())]}")


def jackknife_chi(series, dimH, n_blocks=10):
    """χ = Var/dim H with a block-jackknife error (blocks absorb autocorrelation up to ~len/n_blocks)."""
    x = np.asarray(series, float)
    blocks = np.array_split(np.arange(len(x)), n_blocks)
    full = x.var() / dimH
    loo = np.array([np.delete(x, b).var() / dimH for b in blocks])
    return full, float(np.sqrt((n_blocks - 1) / n_blocks * ((loo - loo.mean()) ** 2).sum()))


def analyse_g2c(base=None):
    """Evaluate the G2c criteria (fixed before the run) from the saved series."""
    base = Path(base or Path(__file__).resolve().parents[1] / "runs")
    table = {}
    for N, grid in ((2, G2C_N2), (3, G2C_N3)):
        dimH = 128 * N * N
        for g in grid:
            f = base / f"g2c_N{N}" / f"g{g:+.2f}.npz"
            if not f.exists():
                continue
            r = np.load(f)
            row = {"acc": float(r["acc"].mean())}
            for k in ("TrD2", "YM", "HK", "y2"):
                chi, err = jackknife_chi(r[k], dimH)
                row[k] = (float(r[k].mean() / dimH), chi, err, autocorr_time(r[k]))
            table[(N, g)] = row
    for (N, g), row in sorted(table.items()):
        print(f"N={N} g={g:+.2f} acc {row['acc']:.2f} | " + " | ".join(
            f"{k}: {m:.4g}, χ {c:.4g} ± {e:.2g}, τ {t:.0f}" + (" [τ>50: not interpreted]" if t > 50 else "")
            for k, (m, c, e, t) in ((k, v) for k, v in row.items() if k != "acc")))

    def verdict(obs, window):
        peaks = {}
        for N, grid in ((2, G2C_N2), (3, G2C_N3)):
            pts = [(g, table[(N, g)][obs]) for g in grid if (N, g) in table and window[1] <= g <= window[0]
                   and table[(N, g)][obs][3] <= 50 and table[(N, g)]["acc"] >= 0.5]
            if pts:
                g_pk, (m, c, e, t) = max(pts, key=lambda q: q[1][1])
                interior = g_pk not in (max(p[0] for p in pts), min(p[0] for p in pts))
                peaks[N] = (g_pk, c, e, interior)
        if 2 not in peaks or 3 not in peaks:
            return f"{obs}: incomplete ({sorted(peaks)})"
        (g2, c2, e2, in2), (g3, c3, e3, in3) = peaks[2], peaks[3]
        nearest = min(G2C_N3, key=lambda q: abs(q - g2))
        idx = list(G2C_N3)
        loc_ok = abs(idx.index(g3) - idx.index(nearest)) <= 1
        grow = (c3 - c2) > 3 * np.hypot(e2, e3)
        ok = in2 and in3 and loc_ok and grow
        return (f"{obs} in g∈[{window[1]}, {window[0]}]: N=2 peak g={g2:+.2f} χ={c2:.4g}±{e2:.2g} (interior {in2}); "
                f"N=3 peak g={g3:+.2f} χ={c3:.4g}±{e3:.2g} (interior {in3}); location ok {loc_ok}; grows >3σ {grow} "
                f"⇒ {'SUPPORTS a transition' if ok else 'crossover (criteria not met)'}")
    print("\nCandidate A:", verdict("YM", (-1.0, -4.0)))
    print("Candidate B:", verdict("y2", (-4.0, -8.0)))
    print("Candidate B:", verdict("HK", (-4.0, -8.0)))
    return table


def classical_vacuum(C: ProductConfig, g, seed=100, steps=4000, lr=0.01, fast: "FastFields | None" = None):
    """(x*, y*): the gradient-flow minimum of S over (gauge+base, Higgs) at coupling g (G2d null-model background;
    G2e ordered start). fast: run the flow on that device and precision (the start only needs to be near the vacuum)."""
    nX, nH = C.dims
    gg = torch.Generator().manual_seed(seed)
    x0 = 0.3 * torch.randn(4, nX // 4, generator=gg, dtype=torch.float64)
    y0 = 0.3 * torch.randn(nH, generator=gg, dtype=torch.float64)
    if fast is None:
        x, y = x0.requires_grad_(True), y0.requires_grad_(True)
        s = minimise([x, y], lambda: C.action(*C.fields(x, y), g)[0], steps=steps, lr=lr)
        return x.detach(), y.detach(), s
    x = x0.to(fast.device, fast.rt).requires_grad_(True)
    y = y0.to(fast.device, fast.rt).requires_grad_(True)
    s = minimise([x, y], lambda: ProductConfig.action(*fast.fields(x, y), g)[0], steps=steps, lr=lr)
    return x.detach().cpu().double(), y.detach().cpu().double(), s


def _summary(r, N, g, tag):
    dimH = 128 * N * N
    line = f"{tag} N={N} g={g:+.2f}: acc {r['acc'].mean():.2f} ε {r['eps']:.4f}"
    for k in ("S", "TrD2", "YM", "HK", "x2", "y2"):
        v = r[k]
        line += f" | {k} {v.mean() / dimH:.5g} χ {v.var() / dimH:.4g} τ {autocorr_time(v):.1f}"
    y2 = r["y2"]
    return line + f" | r_y2 {y2.var() / y2.mean() ** 2:.4g}"


def validate_mixed(points=((2, -2.0), (2, -5.5), (2, -8.0), (3, -5.5))):
    """Mixed-precision GPU HMC vs G2c's CPU results (criterion fixed in advance: agreement within 3σ)."""
    from . import identify
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    base = Path(__file__).resolve().parents[1] / "runs"
    out = base / "g2_mixed_validation"
    out.mkdir(parents=True, exist_ok=True)
    cfgs = {}
    for N, g in points:
        if N not in cfgs:
            C = ProductConfig(fuzzy.FuzzyProduct(N), th, physical=True)
            cfgs[N] = (C, FastFields(C, "cuda", torch.complex64), FastFields(C, "cuda", torch.complex128))
        C, F32, F64 = cfgs[N]
        import time
        t0 = time.time()
        r = hmc(C, g, force=F32, energy=F64)
        dt = time.time() - t0
        np.savez(out / f"N{N}_g{g:+.2f}.npz", **r)
        ref = np.load(base / f"g2c_N{N}" / f"g{g:+.2f}.npz")
        dimH = 128 * N * N
        verdicts = []
        for k in ("TrD2", "YM", "HK", "y2"):
            a, b = r[k], ref[k]
            ea = a.std() * math.sqrt(autocorr_time(a) / len(a))
            eb = b.std() * math.sqrt(autocorr_time(b) / len(b))
            dm = abs(a.mean() - b.mean()) / math.hypot(ea, eb)
            ca, cea = jackknife_chi(a, dimH)
            cb, ceb = jackknife_chi(b, dimH)
            dc = abs(ca - cb) / math.hypot(cea, ceb)
            verdicts.append(dm < 3 and dc < 3)
            print(f"  N={N} g={g:+.2f} {k}: mean Δ {dm:.1f}σ, χ Δ {dc:.1f}σ", flush=True)
        print(f"N={N} g={g:+.2f}: acc {r['acc'].mean():.2f} (CPU {ref['acc'].mean():.2f}), {dt / 60:.1f} min ⇒ "
              f"{'AGREES' if all(verdicts) else 'DISAGREES'}", flush=True)


G2D_N2_EXT = (-9.0, -10.0, -11.0, -12.0, -14.0, -16.0)
G2D_NULL_N2 = (-4.0, -5.0, -5.5, -6.0, -7.0, -8.0) + G2D_N2_EXT
G2D_NULL_N3 = (-4.0, -5.5, -8.0)


def run_g2d():
    """(1) the N = 2 Higgs-window extension; (2) the frozen-gauge null model at N = 2 and N = 3."""
    from . import identify
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    base = Path(__file__).resolve().parents[1] / "runs"
    run_scan(G2D_N2_EXT, 2, "g2d_N2ext")
    for N, grid in ((2, G2D_NULL_N2), (3, G2D_NULL_N3)):
        C = ProductConfig(fuzzy.FuzzyProduct(N), th, physical=True)
        out = base / f"g2d_null_N{N}"
        out.mkdir(parents=True, exist_ok=True)
        for g in grid:
            xs, ys, s = classical_vacuum(C, g)
            r = hmc(C, g, x_fixed=xs, q0=ys)
            r["S_classical"] = s
            np.savez(out / f"g{g:+.2f}.npz", **r)
            print(_summary(r, N, g, "null") + f" | S_classical/dimH {s / (128 * N * N):.5g}", flush=True)


def run_g2e(grid=(-11.0, -12.0, -13.0, -14.0, -15.0, -16.0), Ns=(2, 3), n_meas=2000):
    """Ordered vs disordered starts at strong coupling (mixed-precision GPU)."""
    from . import identify
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    base = Path(__file__).resolve().parents[1] / "runs" / "g2e"
    base.mkdir(parents=True, exist_ok=True)
    for N in Ns:
        C = ProductConfig(fuzzy.FuzzyProduct(N), th, physical=True)
        F32, F64 = FastFields(C, "cuda", torch.complex64), FastFields(C, "cuda", torch.complex128)
        dimH = 128 * N * N
        for g in grid:
            xs, ys, _ = classical_vacuum(C, g, fast=F32)
            for start, q0 in (("ordered", torch.cat([xs.reshape(-1), ys])), ("disordered", None)):
                r = hmc(C, g, n_meas=n_meas, q0=q0, force=F32, energy=F64, spectrum_every=50)
                np.savez(base / f"N{N}_g{g:+.2f}_{start}.npz", **r)
                def ms(k):
                    v = r[k]
                    return f"{v.mean() / dimH:.5g}±{v.std() * math.sqrt(autocorr_time(v) / len(v)) / dimH:.2g} (τ {autocorr_time(v):.0f})"
                print(f"G2e N={N} g={g:+.2f} {start:10s}: acc {r['acc'].mean():.2f} | y2 {ms('y2')} | HK {ms('HK')} | YM {ms('YM')}"
                      f" | χ_x2 {r['x2'].var() / dimH:.4g}", flush=True)


def _rho_positive_to_cap(series, max_lag=200):
    """True if ρ(t) never went negative before autocorr_time's lag cap (τ then possibly underestimated)."""
    x = np.asarray(series, float) - np.mean(series)
    return all(np.dot(x[:-t], x[t:]) >= 0 for t in range(1, min(max_lag, len(x) // 2)))


def compare_starts(o, d, dimH, deciding=("y2", "HK"), shown=("YM",)):
    """G2e/G2f reading: HYSTERESIS iff the starts disagree by > 3σ on a deciding observable that is interpreted in
    both runs. Interpreted ⇔ n/τ ≥ 40 (= τ ≤ 50 at n = 2000) and ρ went negative before the lag cap."""
    out, hyst, unread, read = [], False, False, False
    for k in deciding + shown:
        (mo, to), (md, td) = (o[k].mean(), autocorr_time(o[k])), (d[k].mean(), autocorr_time(d[k]))
        eo, ed = o[k].std() * math.sqrt(to / len(o[k])), d[k].std() * math.sqrt(td / len(d[k]))
        z = (mo - md) / math.hypot(eo, ed)
        valid = all(len(r[k]) / t >= 40 and not _rho_positive_to_cap(r[k]) for r, t in ((o, to), (d, td)))
        if k in deciding:
            hyst |= valid and abs(z) > 3
            unread |= not valid and abs(z) > 3
            read |= valid
        out.append(f"{k}: ord {mo / dimH:.4f} dis {md / dimH:.4f} ({z:+.1f}σ{'' if valid else ', not interpreted'})")
    return out, ("HYSTERESIS" if hyst else "not interpreted (> 3σ only where n/τ < 40)" if unread
                 else "agree" if read else "not interpreted (no deciding observable has n/τ ≥ 40)")


def run_g2f(grid=(-11.0, -13.0, -15.0), N=4, n_meas=2000, n_extra=4000, tau_max=50, out_dir=None):
    """The G2e protocol at N = 4. A run whose ‖y‖² or HK has τ > tau_max is continued from its final state
    (no rethermalisation, frozen ε, momentum seed 1) by n_extra trajectories."""
    from . import identify
    th = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    base = Path(out_dir or Path(__file__).resolve().parents[1] / "runs" / "g2f")
    base.mkdir(parents=True, exist_ok=True)
    C = ProductConfig(fuzzy.FuzzyProduct(N), th, physical=True, basis_method="gram" if N >= 4 else "svd")
    F32, F64 = FastFields(C, "cuda", torch.complex64), FastFields(C, "cuda", torch.complex128)
    dimH = 128 * N * N
    for g in grid:
        xs, ys, _ = classical_vacuum(C, g, fast=F32)
        for start, q0 in (("ordered", torch.cat([xs.reshape(-1), ys])), ("disordered", None)):
            r = hmc(C, g, n_meas=n_meas, q0=q0, force=F32, energy=F64, spectrum_every=50)
            if max(autocorr_time(r["y2"]), autocorr_time(r["HK"])) > tau_max:
                r2 = hmc(C, g, n_therm=0, n_meas=n_extra, eps=float(r["eps"]), q0=torch.from_numpy(r["q_final"]), seed=1,
                         force=F32, energy=F64, spectrum_every=50)
                r = {k: np.concatenate([r[k], r2[k]]) for k in ("S", "TrD2", "YM", "HK", "x2", "y2", "acc", "spectra")} | {
                    "eps": r["eps"], "q_final": r2["q_final"], "n_first": n_meas}
            np.savez(base / f"N{N}_g{g:+.2f}_{start}.npz", **r)
            def ms(k):
                v = r[k]
                return f"{v.mean() / dimH:.5g}±{v.std() * math.sqrt(autocorr_time(v) / len(v)) / dimH:.2g} (τ {autocorr_time(v):.0f})"
            print(f"G2f N={N} g={g:+.2f} {start:10s}: n {len(r['y2'])} acc {r['acc'].mean():.2f} | y2 {ms('y2')} | HK {ms('HK')}"
                  f" | YM {ms('YM')} | χ_x2 {r['x2'].var() / dimH:.4g}", flush=True)


def analyse_g2f(base=None, N=4, grid=(-11.0, -13.0, -15.0)):
    """Reading (rule fixed before the run): the G2e rule per g, plus per-run state signature and 10-block ‖y‖² means."""
    base = Path(base or Path(__file__).resolve().parents[1] / "runs" / "g2f")
    dimH = 128 * N * N
    for g in grid:
        f = {s: base / f"N{N}_g{g:+.2f}_{s}.npz" for s in ("ordered", "disordered")}
        if not all(v.exists() for v in f.values()):
            continue
        o, d = np.load(f["ordered"]), np.load(f["disordered"])
        out, verdict = compare_starts(o, d, dimH)
        print(f"N={N} g={g:+.1f}: " + " | ".join(out) + f"  ⇒ {verdict}")
        paired = []                                        # post-hoc: the starts share momentum seeds, so test the pairs
        for k in ("y2", "HK"):
            df = (o[k] - d[k]) / dimH
            paired.append(f"{k} z {df.mean() / (df.std() * math.sqrt(autocorr_time(df) / len(df))):+.1f}"
                          f" (corr {np.corrcoef(o[k], d[k])[0, 1]:+.2f})")
        print("    post-hoc paired: " + ", ".join(paired))
        for s, r in (("ord", o), ("dis", d)):
            print(f"    {s}: n {len(r['y2'])}  y2/dimH blocks " + " ".join(f"{q.mean() / dimH:.3f}" for q in np.array_split(r["y2"], 10))
                  + f" | YM/dimH {r['YM'].mean() / dimH:.4f} | χ_x2 {r['x2'].var() / dimH:.3g}")


def analyse_g2d_g2e(base=None):
    """Readings for G2d (window extension, frozen-gauge null) and G2e (ordered vs disordered starts)."""
    base = Path(base or Path(__file__).resolve().parents[1] / "runs")
    load = lambda f: np.load(f) if f.exists() else None

    def mean_err(v):
        return v.mean(), v.std() * math.sqrt(autocorr_time(v) / len(v)), autocorr_time(v)

    print("=== G2d step 1: χ_‖y‖² and r = Var/⟨⟩² across the extended window ===")
    for N, folders in ((2, ("g2c_N2", "g2d_N2ext")), (3, ("g2c_N3", "g2d_N3ext"))):
        dimH, rows = 128 * N * N, []
        for fo in folders:
            for f in sorted((base / fo).glob("g*.npz")):
                r = np.load(f)
                c, e = jackknife_chi(r["y2"], dimH)
                rows.append((float(f.stem[1:]), c, e, autocorr_time(r["y2"]), r["y2"].var() / r["y2"].mean() ** 2))
        rows.sort(reverse=True)
        ok = [q for q in rows if q[3] <= 50]
        pk = max(ok, key=lambda q: q[1]) if ok else None
        print(f"N={N}: " + "  ".join(f"g{g:+.1f}:{c:.3f}±{e:.3f}{'*' if t > 50 else ''}" for g, c, e, t, _ in rows))
        print(f"      r: " + "  ".join(f"g{g:+.1f}:{rr:.3f}" for g, *_, rr in rows))
        if pk:
            print(f"      max χ (τ ≤ 50) at g = {pk[0]:+.1f}: {pk[1]:.3f} ± {pk[2]:.3f}" + (" (window edge)" if pk[0] in (ok[0][0], ok[-1][0]) else ""))

    print("\n=== G2d step 2: full vs frozen-gauge null, χ_‖y‖² (rule: explained iff every |Δ| < 3σ) ===")
    explained, signs = True, []
    for N in (2, 3):
        dimH = 128 * N * N
        for f in sorted((base / f"g2d_null_N{N}").glob("g*.npz"), reverse=True):
            g = float(f.stem[1:])
            full = None
            for fo in (f"g2c_N{N}", f"g2d_N{N}ext"):
                full = full if full is not None else load(base / fo / f.name)
            if full is None:
                continue
            nul = np.load(f)
            cf, ef = jackknife_chi(full["y2"], dimH)
            cn, en = jackknife_chi(nul["y2"], dimH)
            d = (cf - cn) / math.hypot(ef, en)
            explained &= abs(d) < 3
            signs.append(d)
            print(f"N={N} g={g:+.1f}: full {cf:.3f}±{ef:.3f}  null {cn:.3f}±{en:.3f}  Δ {d:+.1f}σ"
                  f"  ⟨y2⟩/dimH full {full['y2'].mean() / dimH:.4f} null {nul['y2'].mean() / dimH:.4f}")
    neg = sum(d < -3 for d in signs)
    pos = sum(d > 3 for d in signs)
    print(f"⇒ {'EXPLAINED by the decoupled Higgs model' if explained else 'NOT EXPLAINED by the decoupled Higgs model'}"
          f"; > 3σ points: {pos} with full > null (excess), {neg} with full < null (suppression), of {len(signs)}")

    print("\n=== G2e: ordered vs disordered (hysteresis iff > 3σ on ⟨‖y‖²⟩ or ⟨HK⟩ with τ ≤ 50) ===")
    for N in (2, 3):
        dimH = 128 * N * N
        for g in (-11.0, -12.0, -13.0, -14.0, -15.0, -16.0):
            o = load(base / "g2e" / f"N{N}_g{g:+.2f}_ordered.npz")
            d = load(base / "g2e" / f"N{N}_g{g:+.2f}_disordered.npz")
            if o is None or d is None:
                continue
            out, verdict = compare_starts(o, d, dimH)
            print(f"N={N} g={g:+.1f}: " + " | ".join(out) + f"  ⇒ {verdict}")


G2C_N2 = (-0.5, -1.0, -1.5, -2.0, -2.5, -3.0, -4.0, -5.0, -5.5, -6.0, -7.0, -8.0)
G2C_N3 = (-1.0, -2.0, -3.0, -4.0, -5.5, -8.0)

if __name__ == "__main__":
    arg = sys.argv[1] if len(sys.argv) > 1 else ""
    if arg == "hmc":
        run_g2b()
    elif arg == "g2c":
        run_scan(G2C_N2, 2, "g2c_N2")
        run_scan(G2C_N3, 3, "g2c_N3")
    elif arg == "g2c-analyse":
        analyse_g2c()
    elif arg == "g2d":
        run_g2d()
    elif arg == "validate-mixed":
        validate_mixed()
    elif arg == "g2e":
        run_g2e()
    elif arg == "g2de-analyse":
        analyse_g2d_g2e()
    elif arg == "g2f":
        run_g2f()
    elif arg == "g2f-analyse":
        analyse_g2f()
    elif arg == "g2d-n3ext":
        run_scan((-5.0, -6.0, -7.0, -9.0, -10.0, -11.0, -12.0), 3, "g2d_N3ext", gpu=True)
    else:
        main()
