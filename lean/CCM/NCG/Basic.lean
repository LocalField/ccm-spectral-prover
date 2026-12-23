import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module        -- Algebra ℝ ℂ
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

The single definition of `AFinite` and `HF`, imported by every other module of `CCM/NCG`.

* `AFinite = ℂ × ℍ_ℝ × M₃(ℂ)` — the finite algebra of the Standard Model spectral triple.
  Over `ℝ` it is `2 + 4 + 18 = 24`-dimensional.
* `HF = Fin 64 → ℝ` — one generation of the fermion space.

**Dimensions.** The finite geometry has `H_F = ℂ^32` for one generation (Chamseddine–van Suijlekom,
arXiv:1904.12392), and three generations are obtained by tripling. So 64 **real** = 32 **complex** = one generation;
the 96 in the literature is a **complex** dimension for **three** generations (192 real). The counts are proved in
`NCG/SpinorBimodule.lean` §2.
-/

namespace Compatibility.NCG

/-- `𝒜_finite = ℂ ⊕ ℍ_ℝ ⊕ M₃(ℂ)`, the finite part of the Standard Model spectral triple.
ℝ-dimension: `2 + 4 + 18 = 24`. -/
abbrev AFinite := ℂ × (Quaternion ℝ) × (Matrix (Fin 3) (Fin 3) ℂ)

/-- Fermion Hilbert space for **one generation**: 64 real = 32 complex dimensions, matching
`H_F = ℂ^32` of the irreducible finite geometry. See
`NCG/SpinorBimodule.lean` §2, where `finrank_real_HFGen = 64` and `finrank_complex_HFThree = 96`
are proved. -/
abbrev HF : Type := Fin 64 → ℝ

instance : AddCommGroup HF := inferInstance
instance : Module ℝ HF     := inferInstance

/-! ## Instance sanity checks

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
