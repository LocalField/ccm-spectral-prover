import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Ring commutators and the simplest order-zero cases

`ringCommutator a b = a * b - b * a`. On a plain ring this is Mathlib's Lie bracket `⁅a, b⁆`
(`LieRing.ofAssociativeRing`), by `rfl`: `ringCommutator_eq_lie`.

**Why the bracket notation is not used here.** For endomorphisms of a module, `⁅·,·⁆` does not mean the ring
commutator:

* on `HFBlock →ₗ[ℝ] HFBlock`, `⁅f, g⁆` fails instance synthesis;
* on the `Module.End ℝ HFBlock` spelling it **succeeds**, but resolves to `LinearMap.instLieRingModule.toBracket` — the
  **action** bracket of an endomorphism on its module, *not* the ring commutator. The two print identically, and
  `Ring.lie_def` then has nothing to rewrite.

So `NCG/OrderOne.lean` and the files after it use `ringCommutator` throughout, for endomorphisms and for matrices.
-/

namespace Compatibility.NCG

variable {A : Type*} [Ring A]

/-- The commutator `[a, b] = a*b - b*a`.

Definitionally Mathlib's Lie bracket `⁅a, b⁆` — see `ringCommutator_eq_lie` and the module note. -/
def ringCommutator (a b : A) : A := a * b - b * a

/-- `ringCommutator` **is** Mathlib's ring Lie bracket, by `rfl`. -/
theorem ringCommutator_eq_lie (a b : A) : ringCommutator a b = ⁅a, b⁆ := rfl

/-- Commutators vanish in commutative rings. -/
theorem ringCommutator_comm {A : Type*} [CommRing A] (a b : A) :
    ringCommutator a b = 0 := by
  simp [ringCommutator, mul_comm]

/-- In a direct product ring, the commutator splits component-wise. -/
theorem ringCommutator_prod_eq {A B : Type*} [Ring A] [Ring B]
    (a₁ a₂ : A) (b₁ b₂ : B) :
    ringCommutator ((a₁, b₁) : A × B) (a₂, b₂) =
      (ringCommutator a₁ a₂, ringCommutator b₁ b₂) := by
  ext <;> simp [ringCommutator]

/-- Component-wise zero implies zero commutator in a product ring. -/
theorem ringCommutator_prod_zero {A B : Type*} [Ring A] [Ring B]
    {a₁ a₂ : A} {b₁ b₂ : B}
    (hA : ringCommutator a₁ a₂ = 0) (hB : ringCommutator b₁ b₂ = 0) :
    ringCommutator ((a₁, b₁) : A × B) (a₂, b₂) = 0 := by
  rw [ringCommutator_prod_eq]; exact Prod.ext_iff.mpr ⟨hA, hB⟩

/-- `ℂ` is commutative, so `[a, star b] = 0` for any `a b : ℂ`. -/
theorem order_zero_complex (a b : ℂ) :
    ringCommutator a (star b) = 0 :=
  ringCommutator_comm a (star b)

/-- Order-zero on `ℂ × ℂ` (the two-slot product): fully decided.

This is the warm-up instance — the commutative factor of `AFinite`, where order-zero holds for the
cheapest possible reason. -/
theorem orderZero_complex_pair (a b : ℂ × ℂ) :
    ringCommutator a (star b) = (0 : ℂ × ℂ) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [Prod.star_def]
  rw [ringCommutator_prod_eq]
  exact Prod.ext_iff.mpr ⟨order_zero_complex a₁ b₁, order_zero_complex a₂ b₂⟩

/-- Left and right multiplications always commute (for any ring `A`): `a * (b * c)` and
`b * (a * c)` differ by the commutator. This is the structural basis for why the `J`-left and
`J`-right actions (`a ⊗ JbJ⁻¹` acting on `𝒜 ⊗ 𝒜ᵒᵖ`) commute in the full Connes model. -/
theorem left_right_mul_assoc {A : Type*} [Ring A] (a b c : A) :
    a * (b * c) = b * (a * c) ↔ ringCommutator a b * c = 0 := by
  simp [ringCommutator, sub_mul, mul_assoc]
  constructor
  · intro h; rw [h, sub_self]
  · intro h; exact eq_of_sub_eq_zero h

end Compatibility.NCG
