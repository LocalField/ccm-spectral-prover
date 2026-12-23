import CCM.NCG.Basic

open MulOpposite

/-!
# Order-zero, pointwise form (with the real structure `J`)

`orderZero_realStructure`: the left action of `a` commutes with `J b J⁻¹ : x ↦ x * star b`. The version without
`star`, for the plain bimodule, is `orderZero_regular` in `OrderZeroLinear.lean`.

Both hold by associativity alone, for any algebra (`order_zero_general`). Order-zero is a condition that every
bimodule satisfies, because its left and right actions commute by definition; on the explicit `H_F` it is
`SpinorBimodule.bimod_order_zero`, for **any** pair of embeddings `AFinite →ₐ[ℝ] M₄(ℂ)`. The condition that
constrains `D` is order **one** (`OrderOne.lean`).
-/

namespace Compatibility.NCG

/-! ## Actions on the Hilbert space -/

/-- Left action of `a ∈ A` on the bimodule is left multiplication: `x ↦ a * x`. -/
def L_act {A : Type*} [Mul A] (a : A) : A → A := fun x => a * x

/-- The real structure `J` conjugates the left action into a right action of the adjoint:
`J b J⁻¹ x = x * b*`. -/
def J_act_J_inv {A : Type*} [Mul A] [Star A] (b : A) : A → A := fun x => x * (star b)

/-! ## Order-zero axiom

The left action of `a` and the `J`-conjugated action of `b` commute for all `a, b` in the finite
algebra: `[a, J b J⁻¹] = 0`.
-/

/-- **Order-zero on the regular bimodule, `J`-conjugated form.**
`[L_a, J b J⁻¹] = 0` on `AFinite`, by associativity. -/
theorem orderZero_realStructure (a b : AFinite) :
    L_act a ∘ J_act_J_inv b = J_act_J_inv b ∘ L_act a := by
  funext x
  simp only [L_act, J_act_J_inv, Function.comp_apply]
  exact (mul_assoc a x (star b)).symm

end Compatibility.NCG
