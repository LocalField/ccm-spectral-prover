"""Classical pattern analysis for the real form's strong-coupling condensate (no sampling).

    cd model && PYTHONPATH=. <python> -m spectral.patterns_real

The re-analysis (prereg §11) found the deep strong-coupling condensate to be a constant mode, 1_N ⊗ (colour), and
mostly the central colour U(1) i·1₃. For constant-mode fields D = 1_{N²} ⊗ d, so S_N = N² S_{N=1}, and every
constant-mode ansatz reduces exactly to N = 1. Each ansatz fixes the gauge pattern up to one to four amplitudes; the
Higgs (4 coordinates at N = 1) is minimised freely. "free" is the unrestricted N = 1 minimum (all 4 × 13 gauge
coordinates). Energies are reported per dim H (= 128 at N = 1), so they compare directly with N = 2 minima divided by N².
"""
import math

import numpy as np
import torch

from . import dynamics, fuzzy, scan_real as S

CT = torch.complex128
GRID = (-1.0, -2.0, -3.0, -4.0, -5.0, -6.0, -8.0, -10.0, -12.0, -14.0, -16.0, -18.0, -20.0)


def colour(X):
    """A_F coordinates of (0, 0, X), X ∈ M₃(ℂ) (generator index 6 + 2(3i+j) + u)."""
    c = np.zeros(24)
    for i in range(3):
        for j in range(3):
            c[6 + 2 * (3 * i + j)] = X[i, j].real
            c[6 + 2 * (3 * i + j) + 1] = X[i, j].imag
    return c


def cpart(lam):
    c = np.zeros(24)
    c[0], c[1] = lam.real, lam.imag
    return c


GM = {3: np.diag([1, -1, 0]) / 2, 8: np.diag([1, 1, -2]) / (2 * math.sqrt(3)),
      1: np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]]) / 2, 2: np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]]) / 2}


class Model:
    def __init__(self, theta):
        self.P = fuzzy.FuzzyProduct(1, real=True)
        self.C = dynamics.ProductConfig(self.P, theta)
        self.DF = self.P.D_F(theta)
        P = self.P

        def nab(c):
            A = torch.einsum("k,kab->ab", torch.tensor(c, dtype=CT), P.piF)
            return A + P.J_conj(A, P.U_MF)
        u = {
            "U": nab(colour(1j * np.eye(3))), "C": nab(cpart(1j)), "3": nab(colour(1j * GM[3])),
            "8": nab(colour(1j * GM[8])), "1": nab(colour(1j * GM[1])), "2": nab(colour(1j * GM[2])),
            "d1": nab(colour(1j * np.diag([1, 0, 0]))), "d2": nab(colour(1j * np.diag([0, 1, 0]))),
            "d3": nab(colour(1j * np.diag([0, 0, 1]))),
        }
        u["Y"] = u["U"] - 3 * u["C"]                          # Im Tr = 12 − 3·4 = 0: the unimodular central U(1)
        self.u = u
        # pattern → list over μ of lists of unit names (one amplitude per (μ, unit))
        self.patterns = {
            "0": [[], [], [], []],
            "PU colour-trace U(1)": [["U"], [], [], []],
            "PC ℂ U(1)": [["C"], [], [], []],
            "PZ central (U, C)": [["U", "C"], [], [], []],
            "PY unimodular central": [["Y"], [], [], []],
            "P3 polar λ3": [["3"], [], [], []],
            "P8 polar λ8": [["8"], [], [], []],
            "P′ diagonal colour": [["d1", "d2", "d3"], [], [], []],
            "L su(2)-locked": [["1"], ["2"], ["3"], []],
            "A abelian 4-dir": [["U"], ["C"], ["3"], ["8"]],
        }

    def phi(self, y):
        h = torch.einsum("k,kab->ab", y.to(CT), self.C.Hb)
        return self.DF + h + self.P.J_conj(h, self.P.U_MF)

    def minimise(self, pattern, g, steps=2000, seed=0):
        units = self.patterns[pattern]
        nA = sum(len(us) for us in units)
        best = None
        gen = torch.Generator().manual_seed(seed)
        for a0, y0 in ((0.3, 0.3), (3.0, 0.3)):
            if nA == 0 and a0 == 3.0:
                continue
            a = (a0 * (1 + 0.1 * torch.randn(nA, generator=gen, dtype=torch.float64))).requires_grad_(True)
            y = (y0 * torch.randn(len(self.C.Hb), generator=gen, dtype=torch.float64)).requires_grad_(True)

            def fields():
                k, nab = 0, []
                for us in units:
                    n = torch.zeros(32, 32, dtype=CT)
                    for name in us:
                        n = n + a[k].to(CT) * self.u[name]
                        k += 1
                    nab.append(n)
                return nab, self.phi(y)
            s = dynamics.minimise([a, y], lambda: dynamics.ProductConfig.action(*fields(), g)[0], steps=steps, lr=0.05)
            if best is None or s < best[0]:
                with torch.no_grad():
                    nab, Phi = fields()
                    _, parts = dynamics.ProductConfig.action(nab, Phi, g)
                best = (s, a.detach().numpy().copy(), {k: float(v) for k, v in parts.items()}, [float((n.conj() * n).real.sum()) for n in nab])
        return best

    def minimise_free(self, g, steps=3000, seed=0):
        nX, nH = self.C.dims
        best = None
        for sc in (0.3, 3.0):
            gen = torch.Generator().manual_seed(seed)
            x = (sc * torch.randn(4, nX // 4, generator=gen, dtype=torch.float64)).requires_grad_(True)
            y = (0.3 * torch.randn(nH, generator=gen, dtype=torch.float64)).requires_grad_(True)
            s = dynamics.minimise([x, y], lambda: self.C.action(*self.C.fields(x, y), g)[0], steps=steps, lr=0.05)
            if best is None or s < best[0]:
                xx = x.detach().numpy()
                t = np.sort(np.linalg.eigvalsh(xx @ xx.T))[::-1]
                with torch.no_grad():
                    nab, Phi = self.C.fields(x, y)
                    _, parts = self.C.action(nab, Phi, g)
                best = (s, t / t.sum(), {k: float(v) for k, v in parts.items()})
        return best


def variants():
    th = S.thetas()
    t1 = th["theta1"]
    out = dict(th)
    for lab, f in (("theta1_YR×0.5", 0.5), ("theta1_YR×1.5", 1.5)):
        t = t1.clone(); t[8:] *= f; out[lab] = t
    t = t1.clone(); t[:8] *= 1.5; out["theta1_Dirac×1.5"] = t
    return out


def main(only=None):
    lines = []
    say = lambda s: (lines.append(s), print(s, flush=True))
    for lab, theta in variants().items():
        if only and lab != only:
            continue
        mod = Model(theta)
        mods = dynamics.yukawa_moduli(theta)
        trF = float(torch.trace(mod.DF @ mod.DF).real)
        say(f"\n== {lab}: |Y|² (ν,u,e,d,R) = {[round(float(v), 3) for v in mods]}; g* = −2|Y_R|² = {-2 * float(mods[4]):+.2f}; "
            f"Tr D_F²/32 = {trF / 32:.3f}")
        say("   g | " + " | ".join(p.split()[0] for p in mod.patterns) + " | free (fractions) | winner (ΔS/dimH vs '0', amplitudes)")
        thresholds = {}
        for g in GRID:
            res = {p: mod.minimise(p, g) for p in mod.patterns}
            fr = mod.minimise_free(g)
            s0 = res["0"][0]
            win = min(res, key=lambda p: res[p][0])
            for p, r in res.items():
                if p != "0" and r[0] < s0 - 1e-7 * abs(s0) and p not in thresholds:
                    thresholds[p] = g
            say(f"  {g:+5.0f} | " + " | ".join(f"{res[p][0] / 128:+.4f}" for p in mod.patterns) +
                f" | {fr[0] / 128:+.4f} ({' '.join(f'{v:.2f}' for v in fr[1])}) | {win.split()[0]} "
                f"({(res[win][0] - s0) / 128:+.4f}, amps {np.round(res[win][1], 2).tolist()}, |∇_μ|² {np.round(res[win][3], 1).tolist()})")
            if g in (-6.0, -12.0, -18.0):
                for p in (win, "0"):
                    s, a, parts, n2 = res[p]
                    lap2 = (s - 4 * (parts["YM"] + parts["HK"]) - 4 * g * parts["TrM"]) / 4
                    say(f"        sectors [{p.split()[0]}]: 4·Tr lap² {4 * lap2 / 128:+.4f}, 4·YM {4 * parts['YM'] / 128:+.4f}, "
                        f"4·HK {4 * parts['HK'] / 128:+.4f}, 4g·TrM {4 * g * parts['TrM'] / 128:+.4f}")
        say(f"   onset (first g where the pattern beats '0'): " + ", ".join(f"{p.split()[0]} {g:+.0f}" for p, g in thresholds.items()))
    (S.OUT / f"patterns_{only or 'all'}.txt").write_text("\n".join(lines) + "\n")


def compare_n2(only=None):
    """Item 2: unrestricted N = 2 gradient-flow minima (seed 100, 4000 steps), with S/dim H for comparison with the
    N = 1 patterns, T fractions, and the constant-mode and colour-trace shares of the dominant direction."""
    from . import reanalyse_real as R
    grids = {"theta1": (-4.0, -6.0, -8.0, -9.0, -10.0, -12.0, -16.0), "theta2": (-3.0, -4.0, -5.0, -5.5, -6.0, -8.0),
             "theta3": (-8.0, -12.0, -14.0, -16.0, -18.0, -20.0)}
    th = S.thetas()
    lines = []
    for lab, gs in grids.items():
        if only and lab != only:
            continue
        C = dynamics.ProductConfig(fuzzy.FuzzyProduct(2, real=True), th[lab])
        co = R.Coords(C)
        for g in gs:
            xs, ys, s = dynamics.classical_vacuum(C, g)
            x = xs.numpy()
            w, U = np.linalg.eigh(x @ x.T)
            t = w[::-1] / w.sum()
            v = U[:, -1]
            L, Mm = co.fields(x)
            Ma = np.einsum("m,mijk->ijk", v, Mm)
            c = Ma[..., 6:24].reshape(2, 2, 3, 3, 2)
            m = c[..., 0] + 1j * c[..., 1]
            cbar = (m[0, 0] + m[1, 1]) / 2
            tot = (np.abs(m) ** 2).sum()
            const = 2 * (np.abs(cbar) ** 2).sum() / max(tot, 1e-300)
            tr = np.trace(cbar) / 3
            trs = 3 * abs(tr) ** 2 / max((np.abs(cbar) ** 2).sum(), 1e-300)
            colour_share = tot / max((np.abs(Ma) ** 2).sum(), 1e-300)
            line = (f"N=2 {lab} g={g:+5.1f}: S/dimH {s / 512:+.4f} | fractions {' '.join(f'{q:.3f}' for q in t)} | "
                    f"dominant direction: colour share (coords) {colour_share:.3f}, constant-mode {const:.3f}, colour-trace {trs:.3f}")
            lines.append(line)
            print(line, flush=True)
    (S.OUT / f"patterns_n2_{only or 'all'}.txt").write_text("\n".join(lines) + "\n")


def unimodular_check(gs=(-8.0, -12.0, -16.0, -20.0)):
    """Unrestricted N = 1 minima with and without the unimodular condition τ = 0 (θ₁; best of three seeds). Reports
    T fractions and the dominant direction's colour content. Note: these minima are degenerate (equal S with different
    fractions across seeds), so fractions are indicative only."""
    from . import record_real as RR
    th = S.thetas()
    m = Model(th["theta1"])
    F = RR.RealFrame(m.P)
    out = []
    for label, uni in (("unimodular (τ = 0)", True), ("full real form", False)):
        G = RR.gauge_design(m.P, F, unimodular=uni)
        Gf = G.reshape(len(G), -1)
        Gram = (Gf.conj() @ Gf.T).real.numpy()
        for g in gs:
            best = None
            for seed, sc in ((0, 0.3), (1, 3.0), (2, 1.0)):
                gen = torch.Generator().manual_seed(seed)
                c = (sc * torch.randn(4, len(G), generator=gen, dtype=torch.float64)).requires_grad_(True)
                y = (0.3 * torch.randn(len(m.C.Hb), generator=gen, dtype=torch.float64)).requires_grad_(True)
                fld = lambda: ([torch.einsum("k,kab->ab", c[mu].to(CT), G) for mu in range(4)], m.phi(y))
                sv = dynamics.minimise([c, y], lambda: dynamics.ProductConfig.action(*fld(), g)[0], steps=3000, lr=0.05)
                if best is None or sv < best[0]:
                    best = (sv, c.detach().numpy().copy())
            sv, cc = best
            w, U = np.linalg.eigh(cc @ Gram @ cc.T)
            fr, v = w[::-1] / w.sum(), U[:, -1]
            _, up, dg, tau = RR.split_coords(1, list(v @ cc), unimodular=uni)
            M = np.array([float(q) for q in RR.matrices_M(F, 1, up, dg, tau)[0][0]])
            col = M[6:24].reshape(3, 3, 2) @ np.array([1, 1j])
            tr = np.trace(col) / 3
            e = np.sort(np.linalg.eigvalsh(1j * (col - tr * np.eye(3))))
            gaps = np.diff(e)
            line = (f"{label:20s} g={g:+.0f}: S/dimH {sv / 128:+.4f} | fractions {' '.join(f'{q:.3f}' for q in fr)} | dominant: "
                    f"colour share {(np.abs(col) ** 2).sum() / (M ** 2).sum():.3f}, colour-trace share "
                    f"{3 * abs(tr) ** 2 / max((np.abs(col) ** 2).sum(), 1e-300):.3f}, traceless eigen-gap min/max "
                    f"{gaps.min() / max(gaps.max(), 1e-300):.3f}")
            out.append(line)
            print(line, flush=True)
    (S.OUT / "patterns_unimodular.txt").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    import sys
    torch.set_num_threads(2)
    if len(sys.argv) > 1 and sys.argv[1] == "unimodular":
        unimodular_check()
    elif len(sys.argv) > 1 and sys.argv[1] == "n2":
        compare_n2(sys.argv[2] if len(sys.argv) > 2 else None)
    else:
        main(sys.argv[1] if len(sys.argv) > 1 else None)
