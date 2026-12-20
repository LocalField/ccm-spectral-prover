import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Star.Prod
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Ring commutators and the order-zero warm-up cases

Moved 2026-07-25 from `Compatibility/AdelicOrderZero.lean` (root namespace). Theorem bodies
unchanged; the definition `commutator` was **renamed** to `ringCommutator`.

## Why the rename was forced

The old `def commutator (a b : A) : A := a * b - b * a` sat at the **root namespace** and therefore
collided with Mathlib's own `commutator` (`Mathlib.GroupTheory.Commutator.Basic`, the *group*
commutator). The collision was invisible to `lake build` — no import cone held both — but it made
this file un-importable alongside anything needing group commutators, and it was the first of the
three defects that made the whole NCG cluster mutually un-importable.

## Standing note: this is Mathlib's Lie bracket **on a ring** `[LB]`

Grepped at the v4.29 pin: `Mathlib.Algebra.Lie.OfAssociative` installs
`LieRing.ofAssociativeRing` at priority 100 on **any** ring, with
`of_associative_ring_bracket : ⁅x, y⁆ = x * y - y * x := rfl`. So on a plain ring `ringCommutator`
duplicates `⁅·,·⁆` *definitionally*.

This was the `feedback_grep_the_pin` failure mode — the API exists but is keyed to `LieRing` rather
than to the word "commutator", so a namespace-shaped search misses it. `ringCommutator_eq_lie`
records the identification as `rfl`.

## ⚠ CORRECTION 2026-07-31 — migration is **not** mechanical, and this file is **not** redundant

The paragraph above previously concluded: *"so a later migration to `⁅·,·⁆` is a mechanical rewrite
rather than a re-derivation."* **That is false wherever the ring is `Module.End`,** which is exactly
where the NCG strand needs commutators. `NCG/OrderOne.lean` (N-S1) hit it:

* on `HFBlock →ₗ[ℝ] HFBlock`, `⁅f, g⁆` fails instance synthesis outright — loud, harmless;
* on the `Module.End ℝ HFBlock` spelling it **succeeds**, resolving to
  `LinearMap.instLieRingModule.toBracket` — the **action** bracket of an endomorphism on its module,
  *not* the ring commutator from `LieRing.ofAssociativeRing`.

`Ring.lie_def` then has nothing to rewrite, and the proof dies with "no occurrence of the pattern
`⁅?x, ?y⁆`" on a goal that visibly displays one. The silent-success branch is the dangerous one: it
elaborates further than it should before failing, and the two brackets print identically.

**So the standing advice inverts.** In any `Module.End` setting, use `ringCommutator` and keep
`ringCommutator_eq_lie` as the hook *for plain rings only*. `NCG/OrderOne.lean` uses
`ringCommutator` throughout, at both the endomorphism and the matrix level, and carries the same
`[G]` in its header.

**`[G]` The lesson, which generalises past this file.** This file was logged as duplication awaiting
cleanup — "re-proving bracket facts by hand." It is the opposite: it is the correct tool at the
instance where the notation misfires, and deleting it as redundant would have removed the only thing
that works. That is the `h_bimod` failure with the sign flipped — there, something logged as an open
contract was an artifact; here, something logged as redundant was load-bearing. **Before acting on a
"this is redundant" note, check the instances at the use site, not just the definitions.**
-/

namespace Compatibility.NCG

variable {A : Type*} [Ring A]

/-- The commutator `[a, b] = a*b - b*a`.

Definitionally Mathlib's Lie bracket `⁅a, b⁆` — see `ringCommutator_eq_lie` and the module note. -/
def ringCommutator (a b : A) : A := a * b - b * a

/-- `ringCommutator` **is** Mathlib's ring Lie bracket, by `rfl`. Kept as the migration hook. -/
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
