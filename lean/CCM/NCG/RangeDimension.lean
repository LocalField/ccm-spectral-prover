import CCM.NCG.WeakColour
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Range dimensions of the weak and colour legs — retiring half of a `[∥]`

`RealStructure` §8 and `Doubling` §5 both recorded a **bundled** claim at `[∥]`:

* (i) the *implication* `JRealStructure ⟹ equal finrank`, which needs `J` invertible — and
  `JRealStructure` supplies no clause relating `J` to `J_inv`, so this stays `[∥]`;
* (ii) the *computation* `finrank ℝ (range piWeak) = 6` and `finrank ℝ (range piColour) = 20`,
  which needs **no `J` at all**.

⚠ **Correction 2026-12-15.** (i) is now proved, in `JCoherence.lean` (`finrank_range_eq_of_JRealStructure`).
`JRealStructure` does relate `J` to `J_inv`, through its own clause at `b = 1`, and finite dimension makes the
inverse two-sided.

Holding (ii) at `[∥]` alongside (i) was holding back a provable arithmetic fact because it happened
to be written in the same sentence as a gated implication. This file proves (ii). What it buys: the
necessary condition becomes **informative** — it says *which* pairs could carry a real structure —
rather than merely true. That was the whole reason for wanting the invariant form on record.

`[G]` This does **not** prove (i), and proving (ii) does not shorten (i). The two were only ever
adjacent, never dependent. Do not cite `finrank_range_piWeak` as evidence for the implication.

**Method.** Rank-nullity is avoided entirely. Each leg factors through a *slice* of `AFinite` that
fills the blind summand with zero — `piWeak` never reads colour (`piWeak_colour_blind`), `piColour`
never reads the quaternion (`piColour_weak_blind`) — and on that slice the leg is **injective**, so
`LinearMap.finrank_range_of_inj` gives the answer as the slice's own dimension. The blindness
lemmas that made the order-one test configuration work are exactly what makes this computation
short.

`[G]` **Instance-path hazard, found here and worth knowing tree-wide.** Importing this NCG stack
brings in `Mathlib.Algebra.Lie.OfAssociative` (for the bracket), and that **shadows the `Module ℝ ℂ`
instance**: `#synth Module ℝ ℂ` returns `LieAlgebra.ofAssociativeAlgebra.toModule` here but
`Module.complexToReal ℂ` in a bare Mathlib file. Consequences, both of which cost time:
`Module.Finite ℝ ℂ` **fails to synthesize**, and `Complex.finrank_real_complex` **will not `rw`**
into a goal that prints as `Module.finrank ℝ ℂ`. The instances *are* defeq — so the fix is to supply
`haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal` and to bridge each Mathlib finrank
lemma through a `have ... : ... = n := <lemma>`, where definitional unification does the work `rw`
refuses to. This is the same lesson as `prodEnd` in `Doubling.lean`: **when a rewrite rejects a
pattern that prints identically to the goal, suspect the instance path, not the term.**
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The slices -/

/-- `ℂ × ℍ ↪ AFinite`, filling the colour slot with zero. -/
noncomputable def weakSlice : (ℂ × Quaternion ℝ) →ₗ[ℝ] AFinite :=
  LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Quaternion ℝ) (Matrix (Fin 3) (Fin 3) ℂ))

/-- `ℂ × M₃(ℂ) ↪ AFinite`, filling the quaternion slot with zero. -/
noncomputable def colourSlice : (ℂ × Matrix (Fin 3) (Fin 3) ℂ) →ₗ[ℝ] AFinite :=
  LinearMap.prodMap LinearMap.id (LinearMap.inr ℝ (Quaternion ℝ) (Matrix (Fin 3) (Fin 3) ℂ))

/-! ## §2  Restricting to the slice loses nothing -/

/-- Because `piWeak` is colour-blind, restricting it to the `ℂ × ℍ` slice has the **same range**. -/
theorem range_piWeak_eq_range_slice :
    LinearMap.range piWeak.toLinearMap
      = LinearMap.range (piWeak.toLinearMap ∘ₗ weakSlice) := by
  refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨a, rfl⟩
  exact ⟨(a.1, a.2.1), rfl⟩

/-- Because `piColour` is weak-blind, restricting it to the `ℂ × M₃(ℂ)` slice has the same range. -/
theorem range_piColour_eq_range_slice :
    LinearMap.range piColour.toLinearMap
      = LinearMap.range (piColour.toLinearMap ∘ₗ colourSlice) := by
  refine le_antisymm ?_ (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨a, rfl⟩
  exact ⟨(a.1, a.2.2), rfl⟩

/-! ## §3  On its slice, each leg is injective -/

/-- `piWeak` is injective on the `ℂ × ℍ` slice: its kernel was *entirely* the colour summand. -/
theorem injective_piWeak_slice : Function.Injective (piWeak.toLinearMap ∘ₗ weakSlice) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h : weakMat p.1 (quatM2 p.2) = 0 := hp
  obtain ⟨h1, h2⟩ := (weakMat_eq_zero_iff _ _).1 h
  have hq : p.2 = 0 := quatM2_injective (by rw [h2, map_zero])
  exact Prod.ext h1 hq

/-- `piColour` is injective on the `ℂ × M₃(ℂ)` slice. -/
theorem injective_piColour_slice : Function.Injective (piColour.toLinearMap ∘ₗ colourSlice) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h : colourMat p.1 p.2 = 0 := hp
  obtain ⟨h1, h2⟩ := (colourMat_eq_zero_iff _ _).1 h
  exact Prod.ext h1 h2

/-! ## §4  The computation -/

/-- ★ **`finrank ℝ (range piWeak) = 6`** — the weak leg sees `ℂ ⊕ ℍ`, real dimension `2 + 4`. -/
theorem finrank_range_piWeak :
    Module.finrank ℝ (LinearMap.range piWeak.toLinearMap) = 6 := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h4 : Module.finrank ℝ (Quaternion ℝ) = 4 := Quaternion.finrank_eq_four
  rw [range_piWeak_eq_range_slice, LinearMap.finrank_range_of_inj injective_piWeak_slice,
    Module.finrank_prod, h2, h4]

/-- ★ **`finrank ℝ (range piColour) = 20`** — the colour leg sees `ℂ ⊕ M₃(ℂ)`, real dimension
`2 + 18`. -/
theorem finrank_range_piColour :
    Module.finrank ℝ (LinearMap.range piColour.toLinearMap) = 20 := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  haveI : Module.Finite ℝ (Matrix (Fin 3) (Fin 3) ℂ) := Module.Finite.matrix
  have h2 : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h18 : Module.finrank ℝ (Matrix (Fin 3) (Fin 3) ℂ) = 18 := by
    rw [Module.finrank_matrix, h2]
    simp
  rw [range_piColour_eq_range_slice, LinearMap.finrank_range_of_inj injective_piColour_slice,
    Module.finrank_prod, h2, h18]

/-- ★★ **The asymmetry, as a theorem rather than a reading.** The two legs of the order-one test
configuration have images of *different* dimension. This is the invariant form of why
`not_JRealStructure_piWeak_piColour` had to hold: a real structure conjugates one action into the
other, and conjugation by an invertible map preserves dimension. `[G]` The implication direction
still needs `J` invertible and remains `[∥]` — what is *now* a theorem is the arithmetic that makes
the necessary condition informative.
⚠ **2026-12-15:** the implication is now proved (`finrank_range_eq_of_JRealStructure`, `JCoherence.lean`),
and with it this theorem refutes `(piWeak, piColour)` by dimension
(`not_JRealStructure_piWeak_piColour_of_finrank`). -/
theorem finrank_range_piWeak_ne_piColour :
    Module.finrank ℝ (LinearMap.range piWeak.toLinearMap)
      ≠ Module.finrank ℝ (LinearMap.range piColour.toLinearMap) := by
  rw [finrank_range_piWeak, finrank_range_piColour]
  decide

end Compatibility.NCG
