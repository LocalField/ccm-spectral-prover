import CCM.NCG.Doubling
import CCM.NCG.RangeDimension

/-! # `J`/`J_inv` coherence is forced, and the invariant route is a theorem

`JRealStructure` (`SpinorBimodule` §4) and `JRealStructureGen` (`Doubling` §2) take `J` and `J_inv` as two
arguments, with no *separate* clause relating them. The tree read that as a coherence gap (`RealStructure` §8
`[G]`, `Doubling` §5 `[∥]` (i), the `RangeDimension` header), and held the invariant route at `[∥]` because it
"needs `J` invertible". No new clause is needed:

* **The clause at `b = 1` is the coherence.** `π` and `π'` are unital, so `bimodL π 1 = 1` and
  `bimodR π' (star 1) = 1`, and the `J`-compatibility clause (Connes' axiom `J π(b) J⁻¹ = π'°(b*)`, the
  one clause of `JRealStructure`) reads `J ∘ J_inv = 1` at `b = 1` (`comp_inv_eq_id_of_JRealStructure`). Order
  zero is a separate theorem, `order_zero_of_JRealStructure`.
* **Finite dimension does the rest.** `HFBlock` is finite-dimensional over `ℝ`, so a right inverse is
  two-sided (`LinearMap.comp_eq_id_comm`), and `J_inv ∘ J = 1` (`inv_comp_eq_id_of_JRealStructure`). Every
  witness is a linear equivalence (`JRealStructure.toLinearEquiv`). The same holds on the doubled carrier.

Consequences, proved below:

* ★★ **The invariant route** (`finrank_range_eq_of_JRealStructure`). For the definition as it stands, a real
  structure forces `finrank ℝ (range π) = finrank ℝ (range π')`: conjugation by `J` is a linear automorphism of
  `End_ℝ(HFBlock)` carrying `span L(π A)` onto `span R(π' A)`.
* ★ **A second proof that `(piWeak, piColour)` admits no real structure**, by dimension
  (`not_JRealStructure_piWeak_piColour_of_finrank`, from `finrank_range_piWeak_ne_piColour`'s `6 ≠ 20`), beside
  the kernel route `not_JRealStructure_piWeak_piColour`.
* ★ **The single-block predicate is inhabited** for every `π`: `(π, piOp π)` with
  `J = J_inv = conjTransposeJ` (`jRealStructure_conjTransposeJ`). Until this file the tree had no witness for
  `JRealStructure`.

`[G]` Vacuity check for the invariant route (mandate #8 (iv)): its hypothesis holds for `(π, piOp π)` and fails
for `(piWeak, piColour)`, so the implication is neither empty nor free.

`[G]` Instance path: importing `RangeDimension` brings in the `Module ℝ ℂ` shadow (its header `[G]`), so the
finiteness instances below are built with the same `haveI` as there.

Checked first as a scratch probe (agent-workspace `Formalization/References/ncg_j_coherence_probe.lean`), then
landed on Brody's go, 2026-12-15. Standard axioms only.
-/

namespace Compatibility.NCG

open Matrix

variable (π π' : AFinite →ₐ[ℝ] HFBlock)

/-! ## §1  The clause at `b = 1` -/

theorem bimodL_one : bimodL π 1 = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  show π 1 * x = x
  simp

theorem bimodR_star_one : bimodR π' (star 1) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  show x * π' (star 1) = x
  simp

theorem bimodLGen_one : bimodLGen π 1 = LinearMap.id := by
  show prodEnd (bimodL π 1) (bimodL π 1) = LinearMap.id
  rw [bimodL_one]
  exact LinearMap.ext fun x => rfl

theorem bimodRGen_star_one : bimodRGen π' (star 1) = LinearMap.id := by
  show prodEnd (bimodR π' (star 1)) (bimodR π' (star 1)) = LinearMap.id
  rw [bimodR_star_one]
  exact LinearMap.ext fun x => rfl

/-- ★ **The `J`-compatibility clause at `b = 1` is `J ∘ J_inv = 1`.** -/
theorem comp_inv_eq_id_of_JRealStructure {J J_inv : HFBlock →ₗ[ℝ] HFBlock}
    (hJ : JRealStructure π π' J J_inv) : J ∘ₗ J_inv = LinearMap.id := by
  have h := hJ 1
  rwa [bimodL_one, bimodR_star_one, LinearMap.id_comp] at h

/-- The same on the doubled carrier. -/
theorem comp_inv_eq_id_of_JRealStructureGen {J J_inv : HFGen →ₗ[ℝ] HFGen}
    (hJ : JRealStructureGen π π' J J_inv) : J ∘ₗ J_inv = LinearMap.id := by
  have h := hJ 1
  rwa [bimodLGen_one, bimodRGen_star_one, LinearMap.id_comp] at h

/-! ## §2  Finite dimension: the inverse is two-sided -/

/-- `HFBlock = M₄(ℂ)` is finite-dimensional over `ℝ`, through the `haveI` of `RangeDimension`. -/
instance finiteHFBlock : Module.Finite ℝ HFBlock := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  exact Module.Finite.matrix

/-- The doubled carrier is finite-dimensional over `ℝ`. -/
instance finiteHFGen : Module.Finite ℝ HFGen := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  infer_instance

/-- ★ **`J_inv ∘ J = 1` follows**: in finite dimension a right inverse is two-sided. -/
theorem inv_comp_eq_id_of_JRealStructure {J J_inv : HFBlock →ₗ[ℝ] HFBlock}
    (hJ : JRealStructure π π' J J_inv) : J_inv ∘ₗ J = LinearMap.id :=
  (LinearMap.comp_eq_id_comm ℝ HFBlock).mp (comp_inv_eq_id_of_JRealStructure π π' hJ)

/-- The same on the doubled carrier. -/
theorem inv_comp_eq_id_of_JRealStructureGen {J J_inv : HFGen →ₗ[ℝ] HFGen}
    (hJ : JRealStructureGen π π' J J_inv) : J_inv ∘ₗ J = LinearMap.id :=
  (LinearMap.comp_eq_id_comm ℝ HFGen).mp (comp_inv_eq_id_of_JRealStructureGen π π' hJ)

/-- Every witness of `JRealStructure` is a linear equivalence, with inverse `J_inv`. -/
noncomputable def JRealStructure.toLinearEquiv {J J_inv : HFBlock →ₗ[ℝ] HFBlock}
    (hJ : JRealStructure π π' J J_inv) : HFBlock ≃ₗ[ℝ] HFBlock :=
  LinearEquiv.ofLinear J J_inv (comp_inv_eq_id_of_JRealStructure π π' hJ)
    (inv_comp_eq_id_of_JRealStructure π π' hJ)

/-- Every witness of `JRealStructureGen` is a linear equivalence, with inverse `J_inv`. -/
noncomputable def JRealStructureGen.toLinearEquiv {J J_inv : HFGen →ₗ[ℝ] HFGen}
    (hJ : JRealStructureGen π π' J J_inv) : HFGen ≃ₗ[ℝ] HFGen :=
  LinearEquiv.ofLinear J J_inv (comp_inv_eq_id_of_JRealStructureGen π π' hJ)
    (inv_comp_eq_id_of_JRealStructureGen π π' hJ)

/-! ## §3  The invariant route -/

/-- Left multiplication, as a linear map into `End`. -/
noncomputable def mulLeftEnd : HFBlock →ₗ[ℝ] Module.End ℝ HFBlock := LinearMap.mul ℝ HFBlock

/-- Right multiplication, as a linear map into `End`. -/
noncomputable def mulRightEnd : HFBlock →ₗ[ℝ] Module.End ℝ HFBlock := (LinearMap.mul ℝ HFBlock).flip

theorem mulLeftEnd_eq (x : HFBlock) : mulLeftEnd x = L (R := ℝ) x := by
  ext y : 1
  simp [mulLeftEnd, L]

theorem mulRightEnd_eq (x : HFBlock) : mulRightEnd x = R_op (R := ℝ) x := by
  ext y : 1
  simp [mulRightEnd, R_op]

theorem mulLeftEnd_injective : Function.Injective mulLeftEnd := by
  intro x y h
  simpa [mulLeftEnd] using LinearMap.congr_fun h 1

theorem mulRightEnd_injective : Function.Injective mulRightEnd := by
  intro x y h
  simpa [mulRightEnd] using LinearMap.congr_fun h 1

/-- ★★ **The invariant route, for `JRealStructure` as defined.** A real structure forces the two legs to have
images of equal real dimension. Formerly `[∥]` (i) in `Doubling` §5 and `RealStructure` §8. -/
theorem finrank_range_eq_of_JRealStructure {J J_inv : HFBlock →ₗ[ℝ] HFBlock}
    (hJ : JRealStructure π π' J J_inv) :
    Module.finrank ℝ (LinearMap.range π.toLinearMap) =
      Module.finrank ℝ (LinearMap.range π'.toLinearMap) := by
  set E := JRealStructure.toLinearEquiv π π' hJ
  have hE : ∀ b : AFinite, E.conj (bimodL π b) = bimodR π' (star b) := fun b => by
    rw [LinearEquiv.conj_apply]
    exact hJ b
  have hL : Module.finrank ℝ (LinearMap.range (mulLeftEnd ∘ₗ π.toLinearMap)) =
      Module.finrank ℝ (LinearMap.range π.toLinearMap) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective mulLeftEnd mulLeftEnd_injective _).finrank_eq.symm
  have hR : Module.finrank ℝ (LinearMap.range (mulRightEnd ∘ₗ π'.toLinearMap)) =
      Module.finrank ℝ (LinearMap.range π'.toLinearMap) := by
    rw [LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective mulRightEnd mulRightEnd_injective _).finrank_eq.symm
  -- conjugation by `J` carries the left image onto the right image
  have hmap : (LinearMap.range (mulLeftEnd ∘ₗ π.toLinearMap)).map
      (E.conj : Module.End ℝ HFBlock →ₗ[ℝ] Module.End ℝ HFBlock) =
      LinearMap.range (mulRightEnd ∘ₗ π'.toLinearMap) := by
    rw [← LinearMap.range_comp]
    apply SetLike.coe_injective
    rw [LinearMap.coe_range, LinearMap.coe_range]
    ext T
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨star b, ?_⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe]
      rw [mulLeftEnd_eq, mulRightEnd_eq]
      exact (hE b).symm
    · rintro ⟨c, rfl⟩
      refine ⟨star c, ?_⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe]
      rw [mulLeftEnd_eq, mulRightEnd_eq]
      have := hE (star c)
      rw [star_star] at this
      exact this
  rw [← hL, ← hR, ← hmap, LinearEquiv.finrank_map_eq]

/-- ★ **`(piWeak, piColour)` admits no real structure, by dimension**: with `6 ≠ 20`
(`finrank_range_piWeak_ne_piColour`). A second proof of `not_JRealStructure_piWeak_piColour`, by the invariant
route instead of the kernel route. -/
theorem not_JRealStructure_piWeak_piColour_of_finrank (J J_inv : HFBlock →ₗ[ℝ] HFBlock) :
    ¬ JRealStructure piWeak piColour J J_inv := fun hJ =>
  finrank_range_piWeak_ne_piColour (finrank_range_eq_of_JRealStructure piWeak piColour hJ)

/-! ## §4  Not vacuous: a single-block witness -/

/-- ★ **`JRealStructure` is inhabited, for every `π`**: the pair `(π, piOp π)` with
`J = J_inv = conjTransposeJ`. Conjugating a left multiplication by `(·)ᴴ` gives a right multiplication, the
one-block core of `jRealStructureGen_swapJ`.

`[G]` Like `jRealStructureGen_swapJ`, it holds for **every** `π`, with `π' = piOp π` derived from `π`. So it
shows the predicate is inhabitable; it is calibration, not a selector, and says nothing about a real structure
for the physical pair (`Doubling` §5 `[G]`). -/
theorem jRealStructure_conjTransposeJ (π : AFinite →ₐ[ℝ] HFBlock) :
    JRealStructure π (piOp π) conjTransposeJ conjTransposeJ := by
  intro b
  refine LinearMap.ext fun x => ?_
  show (π b * xᴴ)ᴴ = x * piOp π (star b)
  simp [Matrix.conjTranspose_mul]

end Compatibility.NCG
