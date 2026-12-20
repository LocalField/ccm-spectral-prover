# ccm-spectral-prover v0.1

A Lean 4 formalization, at Mathlib v4.29.1, of the Chamseddine–Connes–Marcolli finite spectral triple and of the
Barrett–Glaser fuzzy (0,4) × F product. It comes with a PyTorch model whose trainable family is proved equal to the
Chamseddine–Connes–Marcolli condition set (`isCCMDirac_iff_modelOp`), and with a verdict path that has the Lean kernel
check claims about a saved model record. For one generation it also gives the triple's Krajewski diagram
(`Krajewski.lean`) and the moduli of its Dirac operators: five real moduli, the `|Y|`'s (`diracY_equiv_iff`).

That paragraph is the whole claim of v0.1. Its parts are the rows of [`CLAIMS.md`](CLAIMS.md), each with its Lean
names or its test. Every Lean name there is checked by [`lean/Audit.lean`](lean/Audit.lean) to depend on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`, and CI fails otherwise. There is no `sorry` in the tree.

## The aim of the line, in the author's words

- "the library of babel abstraction as its the proper compression of the intention" (1 Dec 2026)
- "the intention is to make the ccm-spectral-triple a proper autoformalizer with a unified theory of optimization of
  course." (18 Nov 2026)

v0.1 is the formal and model layer of that line. The autoformalizer itself is not part of this release.

## Not claimed in v0.1

- Anything about the autoformalizer's performance. Its experiment record (pre-registrations, runs, the statement-tree
  corpus and the dessins built on it) stays in the development repository for a later release.
- Any physical prediction.
- The Chamseddine–Connes–Mukhanov variant. Some groundwork for it is proved here (Pati–Salam algebra cuts, B−L,
  the projection monoids of `K0PatiSalam.lean`); the variant itself is not claimed.
- K₀(A_F) beyond what `K0AF.lean` proves. CCM 2006 Prop 2.29 is Chamseddine–Connes–Marcolli's; the proved part is the
  group statement. Cancellativity of `VMon` in general is not proved.
- Measured results of the N-scans of the fuzzy model. Their rows stay in the development ledger with the runs they
  come from.

## Layout

| path | what it is |
|---|---|
| `lean/CCM/NCG/` | the finite triple F: the Dirac family D(Y) and the full CCM condition set, its classification, the KO-6 data, order one, K₀, the KO pairing (finite Poincaré duality), the Krajewski diagram, the moduli, the gauge group and charges at one generation |
| `lean/CCM/Fuzzy/` | the fuzzy (0,4) × F product, both the complex model M_N(ℂ) ⊗ A_F and the real form M_N(ℝ) ⊗ A_F, uniform in N; inner fluctuations, covariance, the action's symmetries, the record frame |
| `lean/CCM/FiniteDim/`, `lean/CCM/KMS/` | finite-dimensional Gibbs/KMS states, relative entropy, Klein's inequality |
| `lean/Audit.lean`, `lean/gen_audit.py` | the axiom audit and its generator (from `CLAIMS.md`) |
| `computations/` | the scripts behind the ledger's `computed` rows: the admissible basis and the algebra cuts |
| `model/spectral/` | the trainable triple (`triple.py`, `fuzzy.py`), its admissible basis, records and scan tools |
| `harness/` | the verdict path: `verdict.py` writes a Lean file stating a claim about a saved record and has the kernel check it; `gen_model_basis.py` and `gen_record_frame.py` generate the Lean side of the model's basis and record format |
| `state/verdicts/` | the shipped membership verdicts (finite and real form), each a JSON record and the Lean file the kernel checked |

`verdict.py` also has a `faith` subcommand, the faithfulness ruler of the autoformalizer line. It ships unedited and is
not covered by v0.1's claim.

## Build and test

```bash
# Lean (toolchain in lean/lean-toolchain, Mathlib pinned in lean/lake-manifest.json)
cd lean
lake exe cache get
lake build
lake env lean Audit.lean          # fails on any non-standard axiom
cd ..

# Python (CPU is enough)
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r requirements.txt \
  --index-url https://download.pytorch.org/whl/cpu --extra-index-url https://pypi.org/simple
(cd model && ../.venv/bin/python -m pytest spectral/test_spectral.py -q)
.venv/bin/python -m pytest harness/test_verdict.py -q      # after the Lean build: verdicts call `lake env lean`
```

## Conventions

- **Namespaces.** Module paths are `CCM.*`. The declarations keep the namespaces of the tree they were first written
  in: `Compatibility.NCG` (the finite part), `Compatibility.FiniteDim`, `Compatibility.HarmonicMaass.KMSWindow`, and
  `CCM.Fuzzy` (the product). Other code and the Python tests cite these names, so the release does not rename them.
- **Status tags.** Every claim is tagged: proved in Lean, computed exactly, measured numerically, or open. Nothing
  measured is reported as proved. A Python test that mirrors a Lean theorem is a correspondence check of the Python
  objects, not a second proof; the Lean name is the authority.

## Provenance and license

How the work was done, and where each file comes from: [`PROVENANCE.md`](PROVENANCE.md). Citation:
[`CITATION.cff`](CITATION.cff). License: Apache License 2.0 ([`LICENSE`](LICENSE)), the same as Mathlib's.
