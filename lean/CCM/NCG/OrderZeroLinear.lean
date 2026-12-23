import CCM.NCG.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open MulOpposite
open TensorProduct

/-!
# Order-zero, `LinearMap` form

The order-zero axiom for left and right multiplication as linear maps. The pointwise form, which carries
the real structure `star`, is in `OrderZeroPointwise.lean`.
-/

namespace Compatibility.NCG

/-! ## Left and right actions as `R`-linear maps

Generic over a base commutative ring `R` and `R`-algebra `A`; specialised to `R = ℝ`,
`A = AFinite` below.
-/

variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

/-- Left action `L_a x = a * x`, as an `R`-linear endomorphism of `A`. -/
def L (a : A) : A →ₗ[R] A := LinearMap.mulLeft R a

/-- Right action `R_b x = x * b`, as an `R`-linear endomorphism of `A`.
Combined with the real structure `J` this realises `J b J⁻¹`. -/
def R_op (b : A) : A →ₗ[R] A := LinearMap.mulRight R b

/-! ## Order-zero axiom

For the regular bimodule action, `[L_a, R_b] = 0` is exactly associativity `(a * x) * b = a * (x * b)`.
It holds for *any* `R`-algebra (`order_zero_general`), so it has no Standard-Model-specific content.
-/

/-- **Order-zero on the regular bimodule, `LinearMap` form**, at `AFinite` over `ℝ`.
Note this is the *plain* bimodule statement: no `star`. For the `J`-conjugated version see
`orderZero_realStructure`. -/
theorem orderZero_regular (a b : AFinite) :
    (L (R := ℝ) a) ∘ₗ (R_op (R := ℝ) b) = (R_op (R := ℝ) b) ∘ₗ (L (R := ℝ) a) := by
  apply LinearMap.ext
  intro x
  simp [L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

/-- Generic form: the same statement holds for any `R`-algebra `A`. So
order-zero constrains nothing here. -/
theorem order_zero_general (a b : A) :
    (L (R := R) a) ∘ₗ (R_op (R := R) b) = (R_op (R := R) b) ∘ₗ (L (R := R) a) := by
  apply LinearMap.ext
  intro x
  simp [L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]

end Compatibility.NCG
