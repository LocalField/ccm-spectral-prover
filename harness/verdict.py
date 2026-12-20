"""Verdicts: kernel-checked statements about a single exact record (harness step 1, `state/README.md`).

A theorem is proved once in `lean/` and quantified over the family. A verdict instantiates one at a record and is
checked by the Lean kernel. This module writes the record's data into a generated Lean file, runs the checker, and
stores one JSON record per verdict in `state/verdicts/`.

A result is a verdict only if the file elaborates without errors, uses no `sorry`, and depends on the standard axioms
alone. Anything else is stored with status `error` and is not a verdict. A pin change (toolchain, Mathlib, or the
`lean/` tree) makes a verdict `stale` until `recheck` runs it again.

Statuses: `proved`; `refuted` (a counter-witness was checked); `inconclusive` (the certificate did not close: not
false); `ill-typed` (a `faith.*` candidate that does not elaborate as one proposition); `error` (not a verdict);
`stale`.

Verdict kinds so far:
    struct.membership.finite   the record's exact θ ∈ ℚ¹⁰ gives a CCM Dirac operator: `IsCCMDirac (modelOp θ)`,
                               by `isCCMDirac_modelOp`. True for every θ (the classification), so this verdict carries
                               no information about θ; it exercises the path record → Lean → verdict.
    struct.membership.real     a real-form record (`ccm-fuzzy-real-record/1`) decodes, in Lean, to an admissible field
                               configuration (so its D_A is an even real datum of KO-dimension 2), its A_μ lie in the
                               record's cut, and Tr_{H_F} A_μ = i·τ_μ on and above the diagonal (`RecordDecode.lean`).
                               The decoder's generators and frame are identified with the model's by theorem
                               (`RecordFrame.lean`); the encoder only copies rationals, and refuses a record whose
                               stored basis is not the frame that file was generated from.
    faith.gauge0               a candidate formalization (Lean text) is in the 𝒢₀ orbit of a reference theorem: it is
                               definitionally equal to the reference's statement, certified by gauge fixing + `Iff.rfl`
                               (`prereg/faithfulness_ruler.md`). Not propositional equivalence, which `iff_of_true`
                               makes vacuous for proved references. `inconclusive` is not "unfaithful".

Usage (from the repo root):
    .venv/bin/python -m harness.verdict membership --npz model/runs/real_scan/theta1/N2_g-11.00_ordered.npz
    .venv/bin/python -m harness.verdict membership --theta 1/2,0,...   (10 entries)
    .venv/bin/python -m harness.verdict real-membership --npz model/runs/real_scan/theta1/N2_g-11.00_ordered.npz
    .venv/bin/python -m harness.verdict faith --ref Compatibility.NCG.isCCMDirac_modelOp \
        --candidate '∀ θ : Fin 10 → ℝ, IsCCMDirac (modelOp θ)'
    .venv/bin/python -m harness.verdict recheck
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
STORE = ROOT / "state" / "verdicts"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THETA_FORMAT = "ccm-theta-record/1"


# ---------------------------------------------------------------- exact records
def q(x: Fraction) -> str:
    """`p/q` (or `p`), the repo's exact-rational convention (`model/spectral/record.py`)."""
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def exact(v) -> Fraction:
    """A float64 is a dyadic rational, so `Fraction(float)` is exact. Strings are read as `p/q`."""
    return Fraction(v) if isinstance(v, str) else Fraction(float(v))


def canonical(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def theta_record(theta) -> dict:
    fr = [exact(t) for t in theta]
    if len(fr) != 10:
        raise ValueError(f"θ has {len(fr)} entries, expected 10")
    return {"format": THETA_FORMAT, "theta": [q(t) for t in fr]}


# ---------------------------------------------------------------- pin
def pin() -> dict:
    """What the verdict was checked against. `lean_tree` is the git tree hash of `lean/` at HEAD, and `lean_dirty`
    records uncommitted changes there (a verdict checked against a dirty tree is stored, but flagged)."""
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"]
    git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    return {
        "lean_toolchain": (LEAN / "lean-toolchain").read_text().strip(),
        "mathlib_rev": mathlib,
        "repo_commit": git("rev-parse", "HEAD"),
        "lean_tree": git("rev-parse", "HEAD:lean"),
        "lean_dirty": bool(git("status", "--porcelain", "--", "lean/CCM", "lean/CCM.lean")),
    }


def pin_key(p: dict) -> tuple:
    return (p["lean_toolchain"], p["mathlib_rev"], p["lean_tree"], p["lean_dirty"])


# ---------------------------------------------------------------- Lean
def lean_real(x: Fraction) -> str:
    return f"({x.numerator} : ℝ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℝ)"


MEMBERSHIP_STATEMENT = "theorem verdict : IsCCMDirac (modelOp θ_rec)"


def membership_lean(rec: dict, rec_hash: str) -> str:
    entries = ", ".join(lean_real(Fraction(t)) for t in rec["theta"])
    return f"""import CCM.NCG.ModelBasis

/-! Verdict `struct.membership.finite` for record `{rec_hash}`.
Generated by `harness/verdict.py`; do not edit. -/

open Compatibility.NCG

/-- The record's θ, exact. -/
noncomputable def θ_rec : Fin 10 → ℝ := ![{entries}]

{MEMBERSHIP_STATEMENT} := isCCMDirac_modelOp θ_rec

#print axioms verdict
"""


def run_lean(path: Path, timeout: int = 900) -> dict:
    """Elaborate one file against the built library. Returns errors, sorry use and the axiom list of `verdict`."""
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=LEAN, capture_output=True, text=True,
                          timeout=timeout)
    out = proc.stdout + proc.stderr
    m = re.search(r"'verdict' depends on axioms: \[([^\]]*)\]", out)
    axioms = [a.strip() for a in m.group(1).split(",")] if m and m.group(1).strip() else []
    if m is None and "'verdict' does not depend on any axioms" in out:
        m = True
    return {
        "returncode": proc.returncode,
        "errors": [l for l in out.splitlines() if ": error" in l],
        "sorry": "declaration uses 'sorry'" in out or "sorryAx" in axioms,
        "axioms": axioms,
        "axioms_found": m is not None,
        "output": out.strip(),
    }


def classify(res: dict, success_status: str = "proved") -> str:
    ok = (res["returncode"] == 0 and not res["errors"] and not res["sorry"] and res["axioms_found"]
          and set(res["axioms"]) <= STANDARD_AXIOMS)
    return success_status if ok else "error"


# ---------------------------------------------------------------- verdicts
def write_verdict(claim: str, statement: str, rec: dict, lean_src: str, source: str | None,
                  status=None) -> dict:
    rec_hash = sha256(canonical(rec))
    vid = f"{claim}-{rec_hash[:12]}"
    STORE.mkdir(parents=True, exist_ok=True)
    lean_path = STORE / f"{vid}.lean"
    lean_path.write_text(lean_src)
    p = pin()
    res = run_lean(lean_path)
    verdict = {
        "id": vid,
        "claim": claim,
        "statement": statement,
        "statement_sha256": sha256(statement),
        "record": rec,
        "record_sha256": rec_hash,
        "record_source": source,
        "certificate": {"lean_file": lean_path.name, "lean_sha256": sha256(lean_src), "declaration": "verdict"},
        "pin": p,
        "axioms": res["axioms"],
        "status": status(res, lean_src) if status else classify(res),
        "checked_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
    }
    if verdict["status"] == "error":
        verdict["checker_output"] = res["output"][-4000:]
    (STORE / f"{vid}.json").write_text(json.dumps(verdict, indent=2, ensure_ascii=False) + "\n")
    return verdict


def membership(theta, source: str | None = None) -> dict:
    rec = theta_record(theta)
    return write_verdict("struct.membership.finite", MEMBERSHIP_STATEMENT, rec,
                         membership_lean(rec, sha256(canonical(rec))), source)


# ---------------------------------------------------------------- real-form records
REAL_STATEMENT = ("theorem verdict : (fiberMF {N}).Fields recData.nab recData.Phi ∧ (∀ μ, recData.M μ ∈ recCut {N}) ∧\n"
                  "    ∀ μ i j, i ≤ j → tau {N} (recData.M μ) i j = Complex.I * ((recData.τ μ i j : ℚ) : ℝ)")


def lean_q(x: Fraction) -> str:
    return f"({x.numerator} : ℚ)" if x.denominator == 1 else f"({x.numerator} / {x.denominator} : ℚ)"


def lean_nested(a) -> str:
    return "![" + ", ".join(lean_nested(e) for e in a) + "]" if isinstance(a, list) else lean_q(Fraction(a))


def frame_sha_of_lean() -> str:
    text = (LEAN / "CCM" / "Fuzzy" / "RecordFrame.lean").read_text()
    m = re.search(r"RealFrame`, sha256 `([0-9a-f]{64})` of `as_dict\(\)`", text)
    if not m:
        raise RuntimeError("RecordFrame.lean carries no frame hash; regenerate it")
    return m.group(1)


def real_record_from_npz(path: str) -> dict:
    """The exact record of a real-form scan's final configuration (`record_real.record_config`)."""
    import numpy as np
    import torch
    sys.path.insert(0, str(ROOT / "model"))
    from spectral import dynamics, fuzzy, record_real as RR
    z = np.load(path, allow_pickle=True)
    N = int(re.search(r"N(\d+)_", Path(path).name).group(1))
    th = torch.from_numpy(z["theta_vec"]).to(torch.float64)
    C = dynamics.ProductConfig(fuzzy.FuzzyProduct(N, real=True), th, physical=True,
                               basis_method="gram" if N >= 4 else "svd")
    q_ = torch.from_numpy(z["q_final"]).to(torch.float64)
    nX, _ = C.dims
    return RR.record_config(C, q_[:nX].reshape(4, -1), q_[nX:], meta={"source_q": "q_final"})


def real_lean(rec: dict, rec_hash: str) -> str:
    N = rec["N"]
    P = [(i, j) for i in range(N) for j in range(i + 1, N)]
    T = [(i, j) for i in range(N) for j in range(i, N)]
    L = [[[rec["L"][m][P.index((i, j))] if i < j else "0" for j in range(N)] for i in range(N)] for m in range(4)]
    up = [[[rec["A_upper"][m][P.index((i, j))] if i < j else ["0"] * 22 for j in range(N)] for i in range(N)]
          for m in range(4)]
    tau = [[[rec["tau"][m][T.index((i, j))] if i <= j else "0" for j in range(N)] for i in range(N)] for m in range(4)]
    return f"""import CCM.Fuzzy.RecordDecode

/-! Verdict `struct.membership.real` for record `{rec_hash}` (N = {N}).
Generated by `harness/verdict.py`; do not edit. -/

open CCM.Fuzzy Compatibility.NCG

/-- The record's exact data. -/
def recData : RealRecord {N} where
  θ := {lean_nested(rec["theta"])}
  L := {lean_nested(L)}
  up := {lean_nested(up)}
  dg := {lean_nested(rec["A_diag"])}
  τ := {lean_nested(tau)}
  φ := {lean_nested(rec["phi"])}

{REAL_STATEMENT.format(N=N)} :=
  ⟨recData.admissible, recData.M_mem, fun _ _ _ h => tau_recM _ _ _ h⟩

#print axioms verdict
"""


def real_membership(rec: dict, source: str | None = None) -> dict:
    assert rec["format"] == "ccm-fuzzy-real-record/1"
    if sha256(json.dumps(rec["basis"], sort_keys=True)) != frame_sha_of_lean():
        raise ValueError("the record's basis is not the frame RecordFrame.lean was generated from")
    statement = REAL_STATEMENT.format(N=rec["N"])
    return write_verdict("struct.membership.real", statement, rec, real_lean(rec, sha256(canonical(rec))), source)


# ---------------------------------------------------------------- faithfulness (prereg/faithfulness_ruler.md)
FAITH_FORMAT = "faith-candidate/1"
FAITH_STATEMENT = "theorem verdict : cand ↔ type_of% @{ref}"
FAITH_OPEN = "Compatibility.NCG Compatibility.FiniteDim CCM.Fuzzy"


def faith_lean(ref: str, candidate: str, rec_hash: str) -> str:
    """The candidate arrives as a string literal and is parsed as exactly one term (`runParserCategory`), so its text
    cannot add commands (a `macro_rules` rewriting `Iff.rfl` would otherwise make the certificate vacuous). The proof
    is gauge fixing then `Iff.rfl`, written here: the term is `Iff.rfl` under an `id` type hint, so no lemma can
    enter it (`prereg/faithfulness_ruler.md` §3, §6a)."""
    lit = json.dumps(candidate, ensure_ascii=False)
    return f"""import CCM

/-! Verdict `faith.gauge0` for candidate `{rec_hash}` against `{ref}`.
Generated by `harness/verdict.py`; do not edit. -/

-- `lake env lean` does not apply the package's options: without this an unknown name in a statement becomes an
-- auto-bound variable (`∀ {{cand : Prop}}, cand ↔ R`) instead of an error.
set_option autoImplicit false

open Lean Elab Command in
elab "faith_cand " s:str : command => do
  match Parser.runParserCategory (← getEnv) `term s.getString with
  | .error e => throwError "faith: the candidate is not a single term: {{e}}"
  | .ok stx =>
    elabCommand (← `(def $(mkIdent `cand) : Prop := $(⟨stx⟩)))  -- unhygienic: the name is `cand`
    -- Positions inside the candidate string do not map to this file's lines, so the verdict on the candidate is
    -- stated here, at this command's line: it must elaborate, without errors and without `sorry`.
    if (← get).messages.hasErrors || !(← getEnv).contains `cand then
      throwError "faith: the candidate does not elaborate as a proposition"
    if (← getConstInfo `cand).value!.hasSorry then
      throwError "faith: the candidate uses sorry"

open Lean Meta Elab Tactic in
/-- Gauge fixing (`prereg/faithfulness_ruler.md` §6a): δ-unfold `cand` and every project definition in the goal, so
the comparison is between canonical forms. Meta's `isDefEq` can answer `false` on raw forms the kernel accepts. -/
elab "faith_gauge_fix" : tactic => do
  let env ← getEnv
  let p : Name → Bool := fun n => n == `cand ||
    ((Name.isPrefixOf `Compatibility n || Name.isPrefixOf `CCM n) &&
      (match env.find? n with | some (.defnInfo _) => true | _ => false))
  liftMetaTactic1 fun g => do
    some <$> g.replaceTargetDefEq (← deltaExpand (← g.getType) p)

open {FAITH_OPEN}

faith_cand {lit}

{FAITH_STATEMENT.format(ref=ref)} := by faith_gauge_fix; exact Iff.rfl

#print axioms verdict
"""


def faith_status(res: dict, src: str) -> str:
    """An error on the candidate's line makes the candidate ill-typed (`faith_cand` checks elaboration and `sorry` itself,
    since positions inside the candidate string do not map to the file); errors on the verdict line alone mean the
    certificate did not close (inconclusive); anything else is an error unless `classify` passes."""
    lines = src.splitlines()
    cand_line = next(i for i, l in enumerate(lines, 1) if l.startswith("faith_cand "))
    verdict_line = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem verdict"))
    at = [int(m.group(1)) for e in res["errors"] if (m := re.search(r":(\d+):\d+: error", e))]
    if cand_line in at:
        return "ill-typed"
    if at and all(l == verdict_line for l in at):
        return "inconclusive"          # the certificate did not close (its sorryAx is error recovery, not the candidate)
    if at or res["errors"]:
        return "error"
    return classify(res)


def faith(ref: str, candidate: str, source: str | None = None) -> dict:
    rec = {"format": FAITH_FORMAT, "reference": ref, "candidate": candidate}
    return write_verdict("faith.gauge0", FAITH_STATEMENT.format(ref=ref), rec,
                         faith_lean(ref, candidate, sha256(canonical(rec))), source, status=faith_status)


def recheck() -> list:
    """Re-run every stored verdict whose pin differs from the current one (or that is not `proved`). A verdict whose
    Lean file was edited after it was written is an `error`: the certificate no longer matches its record."""
    current = pin()
    out = []
    for jf in sorted(STORE.glob("*.json")):
        v = json.loads(jf.read_text())
        lean_path = STORE / v["certificate"]["lean_file"]
        src = lean_path.read_text()
        if sha256(src) != v["certificate"]["lean_sha256"]:
            v["status"], v["note"] = "error", "Lean file changed after the verdict was written"
        elif pin_key(v["pin"]) != pin_key(current) or v["status"] != "proved":
            res = run_lean(lean_path)
            st = faith_status(res, src) if v["claim"].startswith("faith.") else classify(res)
            v["pin"], v["axioms"], v["status"] = current, res["axioms"], st
            v["checked_at"] = dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")
        jf.write_text(json.dumps(v, indent=2, ensure_ascii=False) + "\n")
        out.append((v["id"], v["status"]))
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("membership", help="struct.membership.finite for one θ")
    g = m.add_mutually_exclusive_group(required=True)
    g.add_argument("--npz", help="a run file with `theta_vec` (float64, read exactly)")
    g.add_argument("--theta", help="10 comma-separated rationals p/q")
    rm = sub.add_parser("real-membership", help="struct.membership.real for a real-form scan's final configuration")
    rm.add_argument("--npz", required=True, help="a real-form scan run (`q_final`, `theta_vec`)")
    fa = sub.add_parser("faith", help="faith.gauge0: is a candidate formalization in a reference's 𝒢₀ orbit?")
    fa.add_argument("--ref", required=True, help="the reference theorem, fully qualified")
    fa.add_argument("--candidate", required=True, help="the candidate statement, Lean text (one term)")
    sub.add_parser("recheck", help="re-run stored verdicts against the current pin")
    a = ap.parse_args(argv)
    if a.cmd == "membership":
        if a.npz:
            import numpy as np
            theta = list(np.load(a.npz, allow_pickle=True)["theta_vec"])
            source = str(Path(a.npz).resolve().relative_to(ROOT))
        else:
            theta, source = a.theta.split(","), None
        v = membership(theta, source)
        print(v["id"], v["status"], v["axioms"])
        return 0 if v["status"] == "proved" else 1
    if a.cmd == "real-membership":
        rec = real_record_from_npz(a.npz)
        v = real_membership(rec, str(Path(a.npz).resolve().relative_to(ROOT)))
        print(v["id"], v["status"], v["axioms"], "fit residuals:", rec["meta"]["fit_residual_gauge"],
              rec["meta"]["fit_residual_higgs"])
        return 0 if v["status"] == "proved" else 1
    if a.cmd == "faith":
        v = faith(a.ref, a.candidate)
        print(v["id"], v["status"], v["axioms"])
        return 0 if v["status"] == "proved" else 1
    for vid, status in recheck():
        print(vid, status)
    return 0


if __name__ == "__main__":
    sys.exit(main())
