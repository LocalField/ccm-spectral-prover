import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module        -- Algebra ℝ ℂ (v4.29: was Mathlib.Data.Complex.Module)
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Star.Prod

/-!
# NCG/Basic — the carriers of the Connes–Chamseddine finite spectral triple

The **single** definition of `AFinite` (and of `HF`) for the whole NCG strand.

## Why this file exists

Before 2026-07-25, `AFinite` was declared *three times* — in `OrderZero.lean`, `FullOrderZero.lean`
and `SpinorRepresentation.lean` — each at the **root namespace**, in files carrying no `namespace`
declaration at all. `lake build` stayed green only because no import cone contained two of them, so
the collision was invisible to the build while making the three files mutually un-importable. The
strand's own open contract (`h_bimod`, in `Spinor.lean`) therefore could not be stated in the same
file as the order-zero theorems it is supposed to connect to.

Namespacing the three files *separately* would have been worse than the disease: it would have
produced three genuinely distinct constants `…OrderZeroPointwise.AFinite`, `…OrderZeroLinear.AFinite`,
`…Spinor.AFinite`, definitionally equal but not syntactically shared, so a theorem about one would
not apply to another without unfolding. Hence one shared carrier module, imported by the rest.

## Contents

* `AFinite = ℂ × ℍ_ℝ × M₃(ℂ)` — the finite algebra of the Standard Model spectral triple.
  Over `ℝ` it is `2 + 4 + 18 = 24`-dimensional.
* `HF = Fin 64 → ℝ` — one generation of the fermion space, at full size.

  ⚠ **CORRECTION 2026-07-30.** This docstring previously read "the truncated fermion space —
  **Known gap:** the actual Connes–Chamseddine `H_F` is ≈96-dimensional". That was a **units
  mismatch, not a gap**. Verified against Chamseddine–van Suijlekom (arXiv:1904.12392): the
  irreducible finite geometry has `H_F = ℂ^32` (p18), three generations are obtained by *tripling*
  (p19), and `D_F` is `32 × 32` for one generation, `96 × 96` for three (p44). So 64 **real** = 32
  **complex** = one generation exactly; the 96 in the literature is a *complex* dimension for
  *three* generations (192 real). The two numbers were never on the same scale, and `HF` is not
  truncated. All four counts are now theorems in `NCG/SpinorBimodule.lean` §2.
-/

namespace Compatibility.NCG

/-- `𝒜_finite = ℂ ⊕ ℍ_ℝ ⊕ M₃(ℂ)`, the finite part of the Standard Model spectral triple.
ℝ-dimension: `2 + 4 + 18 = 24`. -/
abbrev AFinite := ℂ × (Quaternion ℝ) × (Matrix (Fin 3) (Fin 3) ℂ)

/-- Fermion Hilbert space for **one generation**: 64 real = 32 complex dimensions, matching
`H_F = ℂ^32` of the irreducible finite geometry. Not a truncation — see the ⚠ CORRECTION above and
`NCG/SpinorBimodule.lean` §2, where `finrank_real_HFGen = 64` and `finrank_complex_HFThree = 96`
are proved. -/
abbrev HF : Type := Fin 64 → ℝ

instance : AddCommGroup HF := inferInstance
instance : Module ℝ HF     := inferInstance

/-! ## Instance sanity checks

These are smoke tests, not content. If either fails, everything downstream is invalid.

The `Algebra ℝ AFinite` chain:
```
Algebra ℝ ℂ                            from Complex.Module
Algebra ℝ (Quaternion ℝ)               from Algebra.Quaternion
Algebra ℝ (Matrix (Fin 3) (Fin 3) ℂ)   from Matrix scalar algebra
Algebra ℝ AFinite                      by Prod.algebra over the chain
```
-/

noncomputable example : Algebra ℝ AFinite := inferInstance

/-- The real structure `J` acts componentwise: complex conjugation on `ℂ`, quaternion
conjugation on `ℍ`, conjugate transpose on `M₃(ℂ)`. This pins that Lean synthesised the
intended `Star` instance on each factor. -/
example (c : ℂ) (q : Quaternion ℝ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    star (c, q, m) = (star c, star q, star m) := by
  rfl

end Compatibility.NCG
