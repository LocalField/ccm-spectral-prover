# Provenance

I directed the research and design of the project with the help of various AI systems for drafting, design,
implementation, critique, and proof building, with Claude AI as the main assistant.

— Brody

The proofs are checked by the Lean kernel. `lean/Audit.lean` checks their axioms, and CI rebuilds everything from the
pinned toolchain and Mathlib.

## Source of the files

This repository was cut on 2026-12-20 from a private development repository, branch `tree-next`, commit `4a742d6`. The
development history is not included.

That history is only a partial record. It begins on 2026-10-26, with files ported from earlier work: 20 modules of
`lean/CCM/NCG/`, the 8 modules of `lean/CCM/FiniteDim/`, `lean/CCM/KMS/EpsKMS.lean`, the scripts in `computations/`,
and the first version of `model/spectral/`. The ideas and refinements came from many sources over a longer period, and
not all of them were written down.

The namespaces `Compatibility.NCG`, `Compatibility.FiniteDim` and `Compatibility.HarmonicMaass.KMSWindow` come from the
earlier work.
