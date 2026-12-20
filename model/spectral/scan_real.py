"""The real-form scan (prereg/real_form_scan.md, approved 2026-10-30).

    cd model && PYTHONPATH=. <CUDA python> -m spectral.scan_real run      # resumable: finished runs are skipped
    cd model && PYTHONPATH=. <CUDA python> -m spectral.scan_real plan     # list the runs and their status

Runs go to model/runs/real_scan/<theta>/N<N>_g<g>_<start>.npz, one file per run, written when the run finishes.
The log prints bookkeeping only (n, acceptance, the largest τ, lengthening, time), not observable means: the analysis
is written and committed before any result is read.
"""
import math
import subprocess
import sys
import time
from pathlib import Path

import numpy as np
import torch

from . import dynamics, fuzzy, identify, triple

OUT = Path(__file__).resolve().parents[1] / "runs" / "real_scan"
WEAK = (-0.5, -1.0, -1.5, -2.0, -2.5, -3.0, -4.0, -5.5, -8.0)
STRONG = (-10.0, -11.0, -12.0, -13.0, -14.0, -16.0)
THETA2_STRONG = (-10.0, -12.0)
N_THERM, N_MEAS, N_EXTRA, TAU_MAX, SPEC_EVERY = 300, 2000, 4000, 50, 20
SEEDS = {"disordered": 2, "ordered": 1}          # independent momentum seeds for paired starts (G2f lesson)
WEAK_SEED = 0
DECIDING = ("TrD2", "y2", "HK")                   # lengthen if any of these has τ > TAU_MAX


def thetas():
    """θ₁ = teacher 101; θ₂ = same Tr D_F², |Y_R|² halved, Dirac Yukawas scaled up; θ₃ = 1.5 θ₁ (prereg §4)."""
    t1 = identify.teacher(triple.AdmissibleDirac(), 101, 1.0)[0].detach()
    P = fuzzy.FuzzyProduct(1)
    tr = lambda t: float(torch.trace(P.D_F(t) @ P.D_F(t)).real)
    T, M = tr(t1), 2 * float(dynamics.yukawa_moduli(t1)[4])
    s = math.sqrt((T - M / 2) / (T - M))
    t2 = t1.clone()
    t2[:8] *= s
    t2[8:] /= math.sqrt(2)
    assert abs(tr(t2) - T) < 1e-12 * T
    return {"theta1": t1, "theta2": t2, "theta3": 1.5 * t1}


def plan():
    """(θ label, N, g, start) in run order: cheap and early-readable first, N = 4 strong coupling last."""
    out = []
    for N in (2, 3):
        out += [("theta1", N, g, "disordered") for g in WEAK]
    for lab in ("theta2", "theta3"):
        for N in (2, 3):
            out += [(lab, N, g, "disordered") for g in WEAK]
    for N in (2, 3):
        out += [("theta2", N, g, "disordered") for g in THETA2_STRONG]
    for N in (2, 3):
        out += [("theta1", N, g, s) for g in STRONG for s in ("ordered", "disordered")]
    out += [("theta1", 4, g, "disordered") for g in WEAK]
    out += [("theta1", 4, g, s) for g in STRONG for s in ("ordered", "disordered")]
    return out


def path(lab, N, g, start):
    return OUT / lab / f"N{N}_g{g:+.2f}_{start}.npz"


def commit():
    try:
        return subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True,
                              cwd=Path(__file__).resolve().parents[2]).stdout.strip()
    except OSError:
        return "unknown"


def one(C, F32, F64, lab, N, g, start):
    t0 = time.time()
    if start == "ordered":
        xs, ys, _ = dynamics.classical_vacuum(C, g, fast=F32)
        q0, seed = torch.cat([xs.reshape(-1), ys]), SEEDS["ordered"]
    else:
        q0, seed = None, (SEEDS["disordered"] if g in STRONG or g in THETA2_STRONG else WEAK_SEED)
    kw = dict(force=F32, energy=F64, spectrum_every=SPEC_EVERY, observables=True)
    r = dynamics.hmc(C, g, n_therm=N_THERM, n_meas=N_MEAS, q0=q0, seed=seed, **kw)
    taus = {k: dynamics.autocorr_time(r[k]) for k in DECIDING}
    lengthened = max(taus.values()) > TAU_MAX
    if lengthened:
        r2 = dynamics.hmc(C, g, n_therm=0, n_meas=N_EXTRA, eps=float(r["eps"]), q0=torch.from_numpy(r["q_final"]),
                          seed=seed + 1000, **kw)
        keys = ("S", "TrD2", "YM", "HK", "x2", "y2", "acc", "spectra", "T", "gauge_spectra", "configs")
        r = {k: np.concatenate([r[k], r2[k]]) for k in keys} | {"eps": r["eps"], "q_final": r2["q_final"]}
        taus = {k: dynamics.autocorr_time(r[k]) for k in DECIDING}
    meta = dict(theta=lab, N=N, g=g, start=start, seed=seed, lengthened=lengthened, commit=commit(),
                seconds=time.time() - t0, date=time.strftime("%Y-%m-%d %H:%M:%S"))
    f = path(lab, N, g, start)
    f.parent.mkdir(parents=True, exist_ok=True)
    tmp = f.with_name(f.stem + ".tmp.npz")
    np.savez(tmp, **r, theta_vec=C.theta.numpy(), meta=np.array(repr(meta)))
    tmp.rename(f)
    print(f"{lab} N={N} g={g:+.1f} {start:10s}: n {len(r['S'])} acc {r['acc'].mean():.2f} max τ {max(taus.values()):.0f}"
          f"{' (lengthened)' if lengthened else ''}  {time.time() - t0:.0f}s", flush=True)


def run():
    th = thetas()
    todo = [p for p in plan() if not path(*p).exists()]
    print(f"real-form scan: {len(plan())} runs planned, {len(todo)} to do; commit {commit()}", flush=True)
    cache = {}
    for lab, N, g, start in todo:
        if (lab, N) not in cache:
            cache.clear()
            torch.cuda.empty_cache()
            C = dynamics.ProductConfig(fuzzy.FuzzyProduct(N, real=True), th[lab], physical=True,
                                       basis_method="gram" if N >= 4 else "svd")
            cache[(lab, N)] = (C, dynamics.FastFields(C, "cuda", torch.complex64),
                               dynamics.FastFields(C, "cuda", torch.complex128))
        one(*cache[(lab, N)], lab, N, g, start)
    print("real-form scan: done", flush=True)


# ---------------------------------------------------------------- analysis (prereg §3–§4; written before any result was read)
#
# Operationalisations fixed before reading results (the prereg's words, made computable):
# * P1 "step in r between adjacent couplings": the increment Δr_i over (g_i, g_i+1) minus the smooth expectation from
#   the neighbouring increments' slopes, Δg_i · (Δr_{i-1}/Δg_{i-1} + Δr_{i+1}/Δg_{i+1})/2 (one-sided at the ends);
#   error from the four r errors in quadrature. A χ₂ "step" is the same test on χ₂; a χ₂ "kink" is a second difference
#   of χ₂ larger than 3σ. A feature "at g" is located at the midpoint of its interval (kink: at g_i).
# * P2 per-N classification compares N with N = 2 (N = 3 and N = 4 each), so g_gap(N) exists for N = 3, 4.
# * P3 uses the disordered start; strong-coupling runs enter P1–P3 through their disordered start, and the ordered
#   start only through the hysteresis rule.
# * θ tests: feature locations are (i) argmax over the weak grid of χ_YM = Var(YM)/dim H, (ii) g_gap(3) from P2,
#   (iii) the steepest change of ⟨α⟩ between adjacent weak couplings. The λ_min(D_A) floor is "moved as predicted"
#   iff ⟨λ_min⟩/|Y_R| at θ₂ (mean over g = −10, −12) is within ±0.05 of the same ratio at θ₁.

ALPHA_NULL = {50: 0.1911, 111: 0.1285, 196: 0.0968}
SHIFT_THETA3 = -2 * 1.25 * 14.6376 / 32


def _load(lab, N, g, start):
    f = path(lab, N, g, start)
    return np.load(f) if f.exists() else None


def _me(v):
    v = np.asarray(v, float)
    t = dynamics.autocorr_time(v)
    return float(v.mean()), float(v.std() * math.sqrt(t / len(v))), float(t)


def _readable(r, k):
    """The prereg's reliability gate for observable k of run r."""
    v = np.asarray(r[k], float)
    t = dynamics.autocorr_time(v)
    return r["acc"].mean() >= 0.5 and len(v) / t >= 40 and not dynamics._rho_positive_to_cap(v)


def lam_min_gauge(r):
    """9th-smallest |λ| of the gauge-only operator per snapshot, and whether every snapshot has exactly 8 zeros."""
    sp = np.sort(np.abs(r["gauge_spectra"]), axis=1)
    zeros = (sp < 1e-9 * sp[:, -1:]).sum(1)
    return sp[:, 8], bool((zeros == 8).all())


def alpha(r):
    T = np.asarray(r["T"], float)
    return (T[:, 0] - T[:, 3]) / T.sum(1)


def series_table(lab, N):
    """Per g (descending): r, χ₂, χ_YM, λ_min(D_∇), λ_min(D_A), α, with errors and readability."""
    dimH = 128 * N * N
    rows = {}
    for g in sorted(set(WEAK) | set(STRONG) | set(THETA2_STRONG), reverse=True):
        r = _load(lab, N, g, "disordered")
        if r is None:
            continue
        m, e, _ = _me(r["TrD2"])
        c2, c2e = dynamics.jackknife_chi(r["TrD2"], dimH)
        cy, cye = dynamics.jackknife_chi(r["YM"], dimH)
        lg, ok8 = lam_min_gauge(r)
        la = np.abs(r["spectra"]).min(1)
        a = alpha(r)
        rows[g] = dict(r=(m / dimH + g / 2, e / dimH), chi2=(c2, c2e), chiYM=(cy, cye), lg=_me(lg)[:2], ok8=ok8,
                       la=_me(la)[:2], alpha=_me(a)[:2], read=_readable(r, "TrD2"))
    return rows


def _steps(gs, vals):
    """Step statistic per adjacent interval: (g_mid, excess, error)."""
    out = []
    v = [x[0] for x in vals]
    e = [x[1] for x in vals]
    for i in range(len(gs) - 1):
        dg = gs[i + 1] - gs[i]
        slopes = []
        if i > 0:
            slopes.append((v[i] - v[i - 1]) / (gs[i] - gs[i - 1]))
        if i + 2 < len(gs):
            slopes.append((v[i + 2] - v[i + 1]) / (gs[i + 2] - gs[i + 1]))
        exp = dg * sum(slopes) / len(slopes) if slopes else 0.0
        idx = [j for j in (i - 1, i, i + 1, i + 2) if 0 <= j < len(gs)]
        out.append(((gs[i] + gs[i + 1]) / 2, v[i + 1] - v[i] - exp, math.sqrt(sum(e[j] ** 2 for j in idx))))
    return out


def _kinks(gs, vals):
    out = []
    for i in range(1, len(gs) - 1):
        h1, h2 = gs[i] - gs[i - 1], gs[i + 1] - gs[i]
        d2 = (vals[i + 1][0] - vals[i][0]) / h2 - (vals[i][0] - vals[i - 1][0]) / h1
        err = math.sqrt(vals[i + 1][1] ** 2 / h2 ** 2 + vals[i][1] ** 2 * (1 / h1 + 1 / h2) ** 2 + vals[i - 1][1] ** 2 / h1 ** 2)
        out.append((gs[i], d2, err))
    return out


def _spacing(gs, g):
    """The local grid step at g."""
    gs = sorted(gs)
    j = min(range(len(gs)), key=lambda i: abs(gs[i] - g))
    nb = [abs(gs[j] - gs[k]) for k in (j - 1, j + 1) if 0 <= k < len(gs)]
    return max(nb) if nb else float("inf")


def verdict_P1(tabs):
    """tabs: {N: series_table}. Returns a list of strings."""
    out, feats_r, feats_c = [], {}, {}
    for N, t in tabs.items():
        gs = sorted(g for g in t if t[g]["read"])
        if len(gs) < 4:
            continue
        st = _steps(gs, [t[g]["r"] for g in gs])
        feats_r[N] = [(gm, x, e) for gm, x, e in st if abs(x) > 3 * e]
        cst = _steps(gs, [t[g]["chi2"] for g in gs])
        ck = _kinks(gs, [t[g]["chi2"] for g in gs])
        feats_c[N] = [(gm, x, e, "step") for gm, x, e in cst if abs(x) > 3 * e] + \
                     [(gk, x, e, "kink") for gk, x, e in ck if abs(x) > 3 * e]
        out.append(f"P1 N={N}: r-steps >3σ at " + (", ".join(f"g≈{gm:+.2f} ({x:+.4f}±{e:.4f})" for gm, x, e in feats_r[N])
                                                   or "none")
                   + "; χ₂ features >3σ at " + (", ".join(f"{k} g≈{gm:+.2f} ({x:+.3f}±{e:.3f})" for gm, x, e, k in feats_c[N])
                                                 or "none"))
    # first-order: r-step at N=3 and N=4 at the same g ± one step, not shrinking by >3σ
    first = []
    if 3 in feats_r and 4 in feats_r:
        allg = sorted(set(tabs[3]) | set(tabs[4]))
        for g3, x3, e3 in feats_r[3]:
            for g4, x4, e4 in feats_r[4]:
                if abs(g3 - g4) <= _spacing(allg, g3) + 1e-9 and np.sign(x3) == np.sign(x4) and \
                        abs(x4) >= abs(x3) - 3 * math.hypot(e3, e4):
                    first.append((g3, g4))
    # χ₂ peak growth exponent a over N = 2, 3, 4 (max over the common readable grid)
    a_txt = "a: n/a"
    if all(N in tabs for N in (2, 3, 4)):
        common = sorted(set.intersection(*[set(g for g in tabs[N] if tabs[N][g]["read"]) for N in (2, 3, 4)]))
        if common:
            mx = {N: max((tabs[N][g]["chi2"] for g in common), key=lambda q: q[0]) for N in (2, 3, 4)}
            x = np.log([2.0, 3.0, 4.0])
            y = np.log([mx[N][0] for N in (2, 3, 4)])
            w = np.array([(mx[N][0] / mx[N][1]) ** 2 for N in (2, 3, 4)])
            A = np.vstack([x, np.ones(3)]).T
            cov = np.linalg.inv(A.T @ (A * w[:, None]))
            coef = cov @ A.T @ (w * y)
            a, ae = float(coef[0]), float(math.sqrt(cov[0, 0]))
            a_txt = f"a = {a:.2f} ± {ae:.2f}"
            if a - 0 >= 1.5:
                first.append(("chi2-growth", a))
    # continuous: χ₂ feature at all three N, within one grid step, converging
    cont = []
    if all(N in feats_c for N in (2, 3, 4)):
        allg = sorted(set().union(*[set(tabs[N]) for N in (2, 3, 4)]))
        for f2 in feats_c[2]:
            m3 = [f for f in feats_c[3] if abs(f[0] - f2[0]) <= _spacing(allg, f2[0]) + 1e-9]
            for f3 in m3:
                m4 = [f for f in feats_c[4] if abs(f[0] - f3[0]) <= _spacing(allg, f3[0]) + 1e-9]
                for f4 in m4:
                    if abs(f4[0] - f3[0]) <= abs(f3[0] - f2[0]) + 1e-9:
                        cont.append((f2[0], f3[0], f4[0]))
    # crossover: χ₂ curves agree across N within 3σ at every common g, no r-step
    cross = False
    if all(N in tabs for N in (2, 3, 4)):
        common = sorted(set.intersection(*[set(g for g in tabs[N] if tabs[N][g]["read"]) for N in (2, 3, 4)]))
        agree = all(abs(tabs[Na][g]["chi2"][0] - tabs[Nb][g]["chi2"][0]) <=
                    3 * math.hypot(tabs[Na][g]["chi2"][1], tabs[Nb][g]["chi2"][1])
                    for g in common for Na, Nb in ((2, 3), (2, 4), (3, 4)))
        cross = bool(common) and agree and not any(feats_r.get(N) for N in (2, 3, 4))
    v = ("first-order-consistent" if first else "continuous-consistent" if cont else
         "crossover-consistent" if cross else "undecided")
    out.append(f"P1 verdict: {v}  [{a_txt}; first-order hits {first}; continuous hits {cont}]")
    return out, v


def classify_gap(tabs, key="lg"):
    """Per N in (3, 4) and g: 'gapless' / 'gapped' / 'undecided' vs N = 2 (prereg P2)."""
    res = {}
    for N in (3, 4):
        if N not in tabs or 2 not in tabs:
            continue
        res[N] = {}
        for g in sorted(set(tabs[N]) & set(tabs[2]), reverse=True):
            if key == "lg" and not (tabs[N][g]["ok8"] and tabs[2][g]["ok8"]):
                res[N][g] = "not applied (zero-mode count)"
                continue
            (l2, e2), (lN, eN) = tabs[2][g][key], tabs[N][g][key]
            d2, dN = 128 * 4, 128 * N * N
            rz = (lN * dN) / (l2 * d2)
            rze = rz * math.hypot(eN / lN, e2 / l2)
            rl = lN / l2
            rle = rl * math.hypot(eN / lN, e2 / l2)
            gl, gp = abs(rz - 1) <= 3 * rze, abs(rl - 1) <= 3 * rle
            res[N][g] = "gapless" if gl and not gp else "gapped" if gp and not gl else "undecided"
    return res


def g_gap(cls):
    """Boundary: midpoint between the last gapless and the first gapped coupling, scanning from weak to strong."""
    gs = sorted(cls, reverse=True)
    for a, b in zip(gs, gs[1:]):
        if cls[a] == "gapless" and cls[b] == "gapped":
            return (a + b) / 2
    return None


def verdict_P2(tabs, key="lg"):
    cls = classify_gap(tabs, key)
    out = [f"P2[{key}] N={N}: " + ", ".join(f"{g:+.1f}:{c}" for g, c in cl.items()) for N, cl in cls.items()]
    if 4 not in cls or 3 not in cls:
        return out + [f"P2[{key}] verdict: undecided (missing sizes)"], "undecided", cls
    b3, b4 = g_gap(cls[3]), g_gap(cls[4])
    both4 = "gapless" in cls[4].values() and "gapped" in cls[4].values()
    allg = sorted(set(tabs[4]) | set(tabs[3]))
    if both4 and b3 is not None and b4 is not None and abs(b4 - b3) <= _spacing(allg, b3) + 1e-9:
        v = "transition-consistent"
    elif b3 is not None and b4 is not None and abs(b4 - b3) > _spacing(allg, b3) + 1e-9:
        v = "crossover-consistent"
    else:
        v = "undecided"
    return out + [f"P2[{key}] g_gap(3) = {b3}, g_gap(4) = {b4}, both phases at N=4: {both4}  ⇒ {v}"], v, cls


def verdict_P3(tabs):
    out = []
    if 2 not in tabs or 4 not in tabs:
        return ["P3 verdict: undecided (missing sizes)"], "undecided"
    res = {}
    for g in sorted(set(tabs[2]) & set(tabs[4]), reverse=True):
        (a2, e2), (a4, e4) = tabs[2][g]["alpha"], tabs[4][g]["alpha"]
        ratio, rerr = a4 / a2, (a4 / a2) * math.hypot(e4 / a4, e2 / a2)
        sym = abs(ratio - 0.505) <= 3 * rerr
        brk = ratio - 0.505 > 3 * rerr and a4 - ALPHA_NULL[196] > 3 * e4
        res[g] = "broken-consistent" if brk else "symmetric-consistent" if sym else "undecided"
        out.append(f"P3 g={g:+.1f}: ⟨α⟩ N=2 {a2:.4f}±{e2:.4f}, N=4 {a4:.4f}±{e4:.4f}, ratio {ratio:.3f}±{rerr:.3f} ⇒ {res[g]}")
    v = "broken-consistent" if "broken-consistent" in res.values() else \
        "symmetric-consistent" if res and all(x == "symmetric-consistent" for x in res.values()) else "undecided"
    return out + [f"P3 verdict: {v}"], v


def strong_coupling():
    out = []
    for N in (2, 3, 4):
        dimH = 128 * N * N
        for g in STRONG:
            o, d = _load("theta1", N, g, "ordered"), _load("theta1", N, g, "disordered")
            if o is None or d is None:
                continue
            lines, verdict = dynamics.compare_starts(o, d, dimH)
            out.append(f"strong N={N} g={g:+.0f}: " + " | ".join(lines) + f"  ⇒ {verdict}")
            for s, r in (("ord", o), ("dis", d)):
                lk = lee_kosterlitz(r, g, dimH)
                if lk:
                    out.append(f"    Lee–Kosterlitz {s}: {lk}")
    # boundary g_b(N): largest jump of ⟨‖y‖²⟩/dim H along the strong grid (disordered start)
    gb = {}
    for N in (2, 3, 4):
        dimH = 128 * N * N
        pts = [(g, _load("theta1", N, g, "disordered")) for g in sorted(STRONG, reverse=True)]
        pts = [(g, r["y2"].mean() / dimH) for g, r in pts if r is not None]
        if len(pts) >= 2:
            j = max(range(len(pts) - 1), key=lambda i: abs(pts[i + 1][1] - pts[i][1]))
            gb[N] = (pts[j][0] + pts[j + 1][0]) / 2
    if len(gb) >= 2:
        Ns = sorted(gb)
        for lab, x in (("1/N", [1 / n for n in Ns]), ("1/N²", [1 / n ** 2 for n in Ns])):
            c = np.polyfit(x, [gb[n] for n in Ns], 1)
            out.append(f"boundary g_b(N) = {gb}; linear fit in {lab}: g_b(∞) ≈ {c[1]:+.2f}")
    return out


def lee_kosterlitz(r, g, dimH, bins=30):
    """Only for a two-peaked ‖y‖²/dim H histogram (dip below half the smaller peak): ΔF at the equal-weight coupling."""
    y = np.asarray(r["y2"], float) / dimH
    E = np.asarray(r["TrD2"], float)
    def hist(gp):
        w = np.exp(-(gp - g) * (E - E.mean()))
        h, edges = np.histogram(y, bins=bins, weights=w / w.sum())
        return h, edges
    h, _ = hist(g)
    pk = [i for i in range(1, bins - 1) if h[i] >= h[i - 1] and h[i] >= h[i + 1] and h[i] > 0]
    if len(pk) < 2:
        return None
    pk = sorted(pk, key=lambda i: -h[i])[:2]
    a, b = sorted(pk)
    dip = min(h[a:b + 1])
    if dip >= 0.5 * min(h[a], h[b]):
        return None
    best = None
    for gp in np.linspace(g - 0.5, g + 0.5, 101):
        hh, _ = hist(gp)
        m = a + int(np.argmin(hh[a:b + 1]))
        wl, wr = hh[:m].sum(), hh[m:].sum()
        if best is None or abs(wl - wr) < best[0]:
            best = (abs(wl - wr), gp, hh, m)
    _, gp, hh, m = best
    pmax = min(hh[:m].max(), hh[m:].max())
    pmin = max(hh[m], 1e-12)
    return f"bimodal; equal weight at g′ = {gp:+.3f}, ΔF = {math.log(pmax / pmin):.2f}"


def theta_tests():
    out = []
    feats = {}
    for lab in ("theta1", "theta2", "theta3"):
        tabs = {N: series_table(lab, N) for N in (2, 3)}
        tabs = {N: t for N, t in tabs.items() if t}
        weak = {N: {g: t[g] for g in t if g in WEAK} for N, t in tabs.items()}
        f = {}
        for N, t in weak.items():
            if not t:
                continue
            f[("chiYM", N)] = max(t, key=lambda g: t[g]["chiYM"][0])
            gs = sorted(t)
            if len(gs) > 1:
                j = max(range(len(gs) - 1), key=lambda i: abs(t[gs[i + 1]]["alpha"][0] - t[gs[i]]["alpha"][0]))
                f[("alpha", N)] = (gs[j] + gs[j + 1]) / 2
        if 2 in weak and 3 in weak:
            cls = classify_gap(weak)
            if 3 in cls:
                f[("g_gap", 3)] = g_gap(cls[3])
        feats[lab] = f
    for (k, N), v1 in feats.get("theta1", {}).items():
        v2, v3 = feats.get("theta2", {}).get((k, N)), feats.get("theta3", {}).get((k, N))
        if v1 is None:
            continue
        line = f"θ-test {k} N={N}: θ₁ {v1:+.2f}"
        if v2 is not None:
            ok = abs(v2 - v1) <= _spacing(WEAK, v1) + 1e-9
            line += f" | θ₂ {v2:+.2f} ({'agrees' if ok else 'differs'})"
        if v3 is not None:
            d = v3 - v1
            res = ("shift confirmed" if abs(d - SHIFT_THETA3) <= 0.5 else "insensitive" if abs(d) <= 0.5 else "undecided")
            line += f" | θ₃ {v3:+.2f} (Δ {d:+.2f} vs predicted {SHIFT_THETA3:+.2f}: {res})"
        out.append(line)
    th = thetas()
    ratios = {}
    for lab, gs in (("theta1", STRONG), ("theta2", THETA2_STRONG)):
        yr = math.sqrt(float(dynamics.yukawa_moduli(th[lab])[4]))
        vals = []
        for N in (2, 3):
            for g in THETA2_STRONG:
                r = _load(lab, N, g, "disordered")
                if r is not None:
                    vals.append(np.abs(r["spectra"]).min(1).mean())
        if vals:
            ratios[lab] = (float(np.mean(vals)), yr, float(np.mean(vals)) / yr)
    if "theta1" in ratios and "theta2" in ratios:
        ok = abs(ratios["theta2"][2] - ratios["theta1"][2]) <= 0.05
        out.append(f"λ_min(D_A) floor at g ∈ {{−10, −12}}: θ₁ {ratios['theta1'][0]:.3f} (|Y_R| {ratios['theta1'][1]:.3f}, "
                   f"ratio {ratios['theta1'][2]:.3f}); θ₂ {ratios['theta2'][0]:.3f} (|Y_R| {ratios['theta2'][1]:.3f}, ratio "
                   f"{ratios['theta2'][2]:.3f}) ⇒ {'moved as predicted' if ok else 'not as predicted'}")
    return out


def analyse():
    tabs = {N: series_table("theta1", N) for N in (2, 3, 4)}
    tabs = {N: t for N, t in tabs.items() if t}
    lines = []
    for N, t in tabs.items():
        lines.append(f"-- θ₁ N={N}: g | r | χ₂ | χ_YM | λmin(D_∇) [8 zeros ok] | λmin(D_A) | α | readable")
        for g, x in t.items():
            lines.append(f"   {g:+6.1f} | {x['r'][0]:+.4f}±{x['r'][1]:.4f} | {x['chi2'][0]:.3f}±{x['chi2'][1]:.3f} | "
                         f"{x['chiYM'][0]:.5f}±{x['chiYM'][1]:.5f} | {x['lg'][0]:.4f}±{x['lg'][1]:.4f} [{x['ok8']}] | "
                         f"{x['la'][0]:.4f}±{x['la'][1]:.4f} | {x['alpha'][0]:.4f}±{x['alpha'][1]:.4f} | {x['read']}")
    l1, v1 = verdict_P1(tabs)
    l2, v2, _ = verdict_P2(tabs, "lg")
    l2a, v2a, _ = verdict_P2(tabs, "la")
    l3, v3 = verdict_P3(tabs)
    lines += l1 + l2 + l2a + l3 + strong_coupling() + theta_tests()
    higgs = "crossover-consistent (default)" if "transition" not in v2 and v1 in ("crossover-consistent", "undecided") \
        else "see P1/P2 at the same g"
    lines.append(f"SUMMARY: P1 {v1}; P2 (D_∇) {v2}; P2 (D_A, descriptive) {v2a}; P3 {v3}; Higgs sector {higgs}")
    text = "\n".join(lines)
    print(text)
    (OUT / "analysis.txt").write_text(text + "\n")
    return text


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "plan":
        for p in plan():
            print(*p, "done" if path(*p).exists() else "todo")
        print(len(plan()), "runs")
    elif len(sys.argv) > 1 and sys.argv[1] == "run":
        run()
    elif len(sys.argv) > 1 and sys.argv[1] == "analyse":
        analyse()
    else:
        print(__doc__)
