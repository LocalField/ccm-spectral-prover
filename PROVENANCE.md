# Provenance

## Who did what

| | |
|---|---|
| Lean, Python and documents | written by Claude models (Anthropic) in Claude Code: mostly Claude Opus 5.5, with Claude Fable 5.2 and Claude Opus 5.6 |
| designs and decisions | Brody |
| review | OpenAI GPT models, relayed by Brody |
| proofs | checked by the Lean kernel. `lean/Audit.lean` checks their axioms, and CI rebuilds everything from the pinned toolchain and Mathlib |

For many of the theorems, the expected statement was written down before the proof was attempted. One person relayed
between the AI sessions.

## Source of the files

This repository was cut on 2026-12-20 from a private development repository, branch `tree-next`, commit `4a742d6`. The
development history is not included.

The development repository began on 2026-10-26 with files ported from earlier private work: 20 modules of
`lean/CCM/NCG/`, the 8 modules of `lean/CCM/FiniteDim/`, `lean/CCM/KMS/EpsKMS.lean`, the scripts in `computations/`,
and the first version of `model/spectral/`. The other Lean modules were written after that.

The namespaces `Compatibility.NCG`, `Compatibility.FiniteDim` and `Compatibility.HarmonicMaass.KMSWindow` come from the
earlier work.
