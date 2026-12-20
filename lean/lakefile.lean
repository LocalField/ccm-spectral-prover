import Lake
open Lake DSL

package ccmSpectralProver where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.1"

/-- The formal layer of the CCM finite spectral triple: `CCM.lean` is the aggregator root. -/
@[default_target]
lean_lib CCM where
  globs := #[.one `CCM, .submodules `CCM]
