# Provenance

## How the work was done

| | |
|---|---|
| Lean, Python and documents | written by Claude models (Anthropic) in Claude Code |
| models, from the development repository's commit trailers | 410 of 410 commits carry a Claude co-author trailer: Claude Opus 5.5 on 399 (2026-10-26 to 2026-12-20), Claude Fable 5.2 on 11 (2026-11-13 to 2026-11-16) |
| designs and decisions | Brody's: every design, and every go to build or run something |
| review | OpenAI GPT models, relayed by Brody |
| process | pre-registration: a test's predictions and reading rules are committed before it runs. One human in the loop relays between AI sessions, including sessions with other providers |
| checking | Lean theorems are checked by the Lean kernel; `lean/Audit.lean` checks their axioms; CI rebuilds everything from the pinned toolchain and Mathlib |

## This release

v0.1 is a fresh repository with one commit. It is cut from the development repository's branch `tree-next` at
`4a742d6` (2026-12-20), which includes the branch `nu-block` at `81fd815` (`NuBlock.lean`). The development history
(410 commits) carries the full experiment record and is not part of this release.

Written for the release, not in the development tree: `README.md`, this file, `CITATION.cff`, `CLAIMS.md` (the
development ledger filtered by the v0.1 rule stated at its top), `lean/Audit.lean`, `lean/gen_audit.py` and
`.github/workflows/ci.yml`. `lean/CCM.lean` is the development root without the modules that stay private.

### Left out of v0.1, and why

| kept in the development repository | why |
|---|---|
| `lean/CCM/Dessin/` (3 files), `lean/CCM/Harness/QuadCriterion.lean` | standalone (nothing imports them); their meaning runs through the statement-tree corpus and the encoder, which belong to the autoformalizer line |
| `prereg/`, `state/` (except `state/verdicts/`), the harness experiments | the autoformalizer's experiment record; v0.1 claims nothing about the autoformalizer's performance |
| `model/spectral/reanalyse_real.py`, `model/spectral/nu_block.py` | they read the saved scan runs, which do not ship |
| `computations/gen3_plan_check.py` | prechecks for a three-generation registration that has not run |
| working notes and plans | not claims |

## Origin of the files (2026-10-26)

Ported on 2026-10-26 from the private development workspace (`agent-workspace`, branch `spectral-triple-v1`, outer
commit `210a393`; Lean tree at Goedel-Prover commit `51fe846`).

| here | source | changes |
|---|---|---|
| `lean/CCM/NCG/*.lean` (20 files) | `Goedel-Prover/src/Compatibility/NCG/` | module paths `Compatibility.NCG.*` → `CCM.NCG.*`; content unchanged |
| `lean/CCM/FiniteDim/{Gibbs, MatrixLog, Umegaki, KleinInequality, KleinEquality, ModularFlow, KMSCentralBlind, KMSDock}.lean` | `Goedel-Prover/src/Compatibility/FiniteDim/` | module paths rewritten; content unchanged |
| `lean/CCM/KMS/EpsKMS.lean` | split out of `Goedel-Prover/src/Compatibility/HarmonicMaass/KMSWindow.lean` | keeps `IsEpsKMSOn`, `.mono`, `.slack`, `isEpsKMSOn_zero_of_tendsto` verbatim; drops the `Cert` bundle |
| `computations/*.py` (7 files) | `Formalization/computations/` (last touched `3fb1d97`) | none |
| `model/spectral/*` | `Atlas/spectral/` (last touched `80818a8`) | `admissible.COMPUTATIONS` now points at `computations/` |

Everything else under `lean/CCM/` was written in the development repository after the port, starting with
`lean/CCM/NCG/DiracFamily.lean` (2026-10-26: the D(Y) family and the full CCM condition set). `harness/theta_to_Y.json`
is the computed map between the model's basis and the Lean generators.

### Inherited namespaces

The Lean declarations keep their source namespaces (`Compatibility.NCG`, `Compatibility.FiniteDim`,
`Compatibility.HarmonicMaass.KMSWindow`), so names match the source tree and the Python tests.
