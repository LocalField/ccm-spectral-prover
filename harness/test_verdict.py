"""The verdict path's negative controls: what must NOT come out as a verdict. Run from the repo root:
`.venv/bin/python -m pytest harness/test_verdict.py -q` (each Lean run takes ~10 s)."""
import json
import shutil
from fractions import Fraction

import pytest

from harness import verdict as V


def test_float_theta_is_read_exactly():
    rec = V.theta_record([0.1] + [0] * 9)
    assert Fraction(rec["theta"][0]) == Fraction(0.1)          # the dyadic value, not 1/10
    assert Fraction(rec["theta"][0]) != Fraction(1, 10)


def test_classify_rejects_sorry_errors_and_extra_axioms():
    good = {"returncode": 0, "errors": [], "sorry": False, "axioms": sorted(V.STANDARD_AXIOMS), "axioms_found": True}
    assert V.classify(good) == "proved"
    assert V.classify({**good, "sorry": True}) == "error"
    assert V.classify({**good, "errors": ["x: error: y"]}) == "error"
    assert V.classify({**good, "axioms": good["axioms"] + ["Lean.ofReduceBool"]}) == "error"
    assert V.classify({**good, "axioms_found": False}) == "error"


def test_sorry_certificate_is_not_a_verdict(tmp_path):
    src = V.membership_lean(V.theta_record([0] * 10), "test").replace(":= isCCMDirac_modelOp θ_rec", ":= sorry")
    f = tmp_path / "sorry_verdict.lean"
    f.write_text(src)
    res = V.run_lean(f)
    assert res["sorry"] and V.classify(res) == "error"


def test_edited_certificate_fails_recheck(tmp_path, monkeypatch):
    monkeypatch.setattr(V, "STORE", tmp_path)
    v = V.membership([Fraction(1, 2)] + [0] * 9, source=None)
    assert v["status"] == "proved"
    lean = tmp_path / v["certificate"]["lean_file"]
    lean.write_text(lean.read_text().replace("(1 / 2 : ℝ)", "(1 / 3 : ℝ)"))
    assert dict(V.recheck())[v["id"]] == "error"
    assert "changed" in json.loads((tmp_path / f"{v['id']}.json").read_text())["note"]


def test_real_record_with_a_foreign_basis_is_refused():
    """The decoder's frame is fixed in RecordFrame.lean; a record carrying another basis must not be encoded."""
    rec = json.loads(next(V.STORE.glob("struct.membership.real-*.json")).read_text())["record"]
    bad = json.loads(json.dumps(rec))
    bad["basis"]["w"][1] = "1/2"
    with pytest.raises(ValueError, match="frame"):
        V.real_membership(bad)


def test_real_record_lean_literal_carries_the_record(tmp_path):
    rec = json.loads(next(V.STORE.glob("struct.membership.real-*.json")).read_text())["record"]
    src = V.real_lean(rec, "test")
    for t in rec["theta"]:
        assert V.lean_q(Fraction(t)) in src
    assert f"RealRecord {rec['N']}" in src


# ---------------------------------------------------------------- faith.gauge0 (prereg/faithfulness_ruler.md)
FAITH_REF = "Compatibility.NCG.isCCMDirac_modelOp"


def test_faith_status_reads_error_lines():
    src = V.faith_lean(FAITH_REF, "True", "test")
    lines = src.splitlines()
    cl = next(i for i, l in enumerate(lines, 1) if l.startswith("faith_cand "))
    vl = next(i for i, l in enumerate(lines, 1) if l.startswith("theorem verdict"))
    bad = {"returncode": 1, "sorry": False, "axioms": [], "axioms_found": False}
    assert V.faith_status({**bad, "errors": [f"f:{cl}:0: error: a", f"f:{vl}:0: error: b"]}, src) == "ill-typed"
    assert V.faith_status({**bad, "errors": [f"f:{vl}:0: error: b"]}, src) == "inconclusive"
    assert V.faith_status({**bad, "errors": ["f:1:0: error: c"]}, src) == "error"
    good = {"returncode": 0, "errors": [], "sorry": False, "axioms": [], "axioms_found": True}
    assert V.faith_status(good, src) == "proved"


@pytest.mark.parametrize("candidate, expected", [
    ("∀ θ : Fin 10 → ℝ, IsCCMDirac (modelOp θ)", "proved"),                                 # the reference itself
    ("∀ θ : Fin 10 → ℝ, IsCCMDirac (∑ j, θ j • opOfTriples (modelTriples j))", "proved"),     # modelOp δ-unfolded: gauge
    ("True", "inconclusive"),                                                   # the vacuity witness (`iff_of_true`)
    ("∀ θ : Fin 10 → ℝ, ¬ IsCCMDirac (modelOp θ)", "inconclusive"),                          # negated conclusion
    ("∀ θ : Fin 10 → ℝ, IsCCMDiracc (modelOp θ)", "ill-typed"),                              # unknown identifier
    ("True) theorem verdict : True := trivial --", "ill-typed"),                             # command injection
    ("True\n\nmacro_rules | `(Iff.rfl) => `(iff_of_true trivial Compatibility.NCG.isCCMDirac_modelOp)",
     "ill-typed"),                                                              # injection that would make Iff.rfl vacuous
])
def test_faith_candidates(tmp_path, monkeypatch, candidate, expected):
    monkeypatch.setattr(V, "STORE", tmp_path)
    v = V.faith(FAITH_REF, candidate)
    assert v["status"] == expected, v.get("checker_output", "")[-800:]


def test_faith_sorry_candidate_is_ill_typed(tmp_path, monkeypatch):
    monkeypatch.setattr(V, "STORE", tmp_path)
    assert V.faith(FAITH_REF, "sorry")["status"] == "ill-typed"
