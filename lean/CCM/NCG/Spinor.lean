import CCM.NCG.Basic
import Mathlib.Algebra.Algebra.Hom

open MulOpposite

/-!
# Order zero for a representation `ρ : AFinite →ₐ[ℝ] End(HF)`

1. `rep_preserves_comm`: an algebra hom carries commuting elements to commuting operators.
2. `spinor_order_zero`: order zero on `HF`, from two hypotheses: `hJ`, that conjugation by `J` sends `ρ b` to
   `ρ (star b)`, and `h_bimod`, that `ρ a` and `ρ (star b)` commute.
3. `regular_rep_order_zero`: order zero for the regular representation, where conjugation by `J` gives a *right*
   multiplication.
4. `j_compatible_bimod`: order zero from `hJ` when `a` and `star b` commute.

The hypothesis `hJ` in 2 and 4 (`J_compatible`) is not Connes' axiom for the real structure, which sends `ρ b` to a
right action (§3). The form used for the finite triple is `JRealStructure` in `SpinorBimodule.lean`, where order zero
is proved with no hypothesis like `h_bimod`.

`HF = Fin 64 → ℝ` has the size of one full generation: 64 real dimensions are 32 complex ones. The 96 in the literature
is the complex dimension of three generations (`SpinorBimodule.lean` §2).
-/

namespace Compatibility.NCG

/-! ## §2  Rep-preserves-commutativity

For ANY algebra hom `ρ : A →ₐ[R] End_R(M)`: if `a * b = b * a` in `A`, then
`ρ(a) ∘ ρ(b) = ρ(b) ∘ ρ(a)` in `End(M)`.

This is the cleanest transferable fact. It does NOT require `J`. The hypothesis `h_comm` is
explicit — it is NOT automatically true in `AFinite` (`M₃(ℂ)` is non-commutative).
-/

variable {R : Type*} [CommSemiring R]
variable {A : Type*} [Semiring A] [Algebra R A]
variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- If `a` and `b` commute in `A`, their images under any algebra hom
`ρ : A →ₐ[R] End_R(M)` commute as linear endomorphisms of `M`. -/
theorem rep_preserves_comm
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (a b : A)
    (h_comm : a * b = b * a) :
    ρ a ∘ₗ ρ b = ρ b ∘ₗ ρ a := by
  -- ρ a ∘ₗ ρ b is definitionally ρ a * ρ b in End_R(M).
  -- AlgHom.map_mul : ρ (a * b) = ρ a * ρ b  (where * = ∘ₗ by rfl).
  show ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, h_comm]

/-! ## §3  Order zero from a left-action form of `J`

Order zero for a spectral triple `(AFinite, H_F, D)` says

  `[ρ(a), J_HF ∘ ρ(b) ∘ J_HF⁻¹] = 0`    for all `a, b : AFinite`.

`spinor_order_zero` derives it from two hypotheses:

* `hJ` (`J_compatible`): `J_HF ∘ ρ(b) ∘ J_HF⁻¹ = ρ(star b)`;
* `h_bimod`: `ρ(a)` and `ρ(star b)` commute on `HF`.

The implication is correct, but the hypotheses are not those of the finite triple. The right-hand side of `hJ` is a
**left** action, while Connes' axiom says that `b ↦ J b* J⁻¹` represents the **opposite** algebra, a *right* action.
With a left action on both sides, order zero for all `a, b` becomes commutativity of `ρ(AFinite)`, which is false for a
faithful `ρ` (§4). `regular_rep_order_zero` (§5) uses the right-action form, `x ↦ x * star b`, and
`SpinorBimodule.lean` uses it in general.
-/

/-- Conjugation by `J_HF` sends `ρ b` to the **left** action of `star b`: `J_HF ∘ ρ(b) ∘ J_HF_inv = ρ(star b)` for all
`b`. Connes' axiom has a right action instead: `JRealStructure` (`SpinorBimodule.lean`). -/
def J_compatible
    [Star A]
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (J_HF : M →ₗ[R] M)
    (J_HF_inv : M →ₗ[R] M) : Prop :=
  ∀ b : A, J_HF ∘ₗ ρ b ∘ₗ J_HF_inv = ρ (star b)

/-- **Order zero on `HF`, from `J_compatible`.** Given `hJ` and `h_bimod` (`ρ(a)` and `ρ(star b)` commute), `ρ(a)`
commutes with `J_HF ∘ ρ(b) ∘ J_HF_inv`. For a faithful `ρ`, `h_bimod` cannot hold for all `a, b` (§4). For the finite
triple use `order_zero_of_JRealStructure` (`SpinorBimodule.lean`), which needs no such hypothesis. -/
theorem spinor_order_zero
    [Star AFinite] [StarRing AFinite]
    (ρ : AFinite →ₐ[ℝ] (HF →ₗ[ℝ] HF))
    (J_HF J_HF_inv : HF →ₗ[ℝ] HF)
    (hJ : J_compatible ρ J_HF J_HF_inv)
    (a b : AFinite)
    (h_bimod : ρ a ∘ₗ ρ (star b) = ρ (star b) ∘ₗ ρ a) :
    ρ a ∘ₗ (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) =
    (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) ∘ₗ ρ a := by
  -- Step 1: substitute J_HF ∘ ρ(b) ∘ J_HF_inv = ρ(star b) via hJ
  rw [hJ b]
  -- Step 2: the goal is now exactly h_bimod
  exact h_bimod

/-! ## §4  What `h_bimod` requires

For `AFinite = ℂ × ℍ × M₃(ℂ)`:

* `ℂ` factor: `α * star β = star β * α`, so `rep_preserves_comm` gives `h_bimod`.
* `ℍ` factor: `q₁ * star q₂ ≠ star q₂ * q₁` in general.
* `M₃(ℂ)` factor: `A * star B ≠ star B * A` in general.

So for a faithful `ρ`, `h_bimod` fails for some `a, b`. In the finite triple the operators that commute are a left and a
right action, and there the commutation is associativity: `SpinorBimodule.bimod_order_zero`, for any pair of embeddings
`AFinite →ₐ[ℝ] M₄(ℂ)`.
-/

/-! ## §5  The regular representation

`orderZero_regular` (`OrderZeroLinear.lean`) proves `(L a) ∘ (R_op b) = (R_op b) ∘ (L a)` for all `a b : AFinite`, where
`L` acts by left multiplication and `R_op` by right multiplication, both on `AFinite` as a module over itself. This is
associativity: `a * (x * b) = (a * x) * b`.

It applies when `ρ` is the regular representation (`ρ(a)(x) = a * x`) and conjugation by `J` gives right multiplication
by `star b`.
-/

/-- Order zero for the regular representation (`AFinite` acting on itself), with `J` in the right-action form: conjugation
by `J` sends `ρ b` to `x ↦ x * star b`. The proof is `mul_assoc`. -/
theorem regular_rep_order_zero
    [Star AFinite] [StarRing AFinite]
    (ρ_reg : AFinite →ₐ[ℝ] (AFinite →ₗ[ℝ] AFinite))
    -- ρ_reg is the left-multiplication representation: ρ_reg(a)(x) = a * x
    (h_reg : ∀ a x : AFinite, ρ_reg a x = a * x)
    -- conjugation by J gives right multiplication by star b
    (J_reg J_reg_inv : AFinite →ₗ[ℝ] AFinite)
    (hJ_reg : ∀ b x : AFinite, (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) x = x * star b)
    (a b : AFinite) :
    ρ_reg a ∘ₗ (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) =
    (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) ∘ₗ ρ_reg a := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  -- Goal: (ρ_reg a)(J_reg ((ρ_reg b)(J_reg_inv x)))
  --     = J_reg ((ρ_reg b)(J_reg_inv ((ρ_reg a) x)))
  -- Use h_reg: (ρ_reg a) y = a * y
  -- Use hJ_reg (at x and at ρ_reg a x): unfolds J ∘ ρ_reg b ∘ J_reg_inv
  have step_l : (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) x = x * star b := hJ_reg b x
  have step_r : (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) (ρ_reg a x) = (ρ_reg a x) * star b :=
    hJ_reg b (ρ_reg a x)
  -- Unfold the comp applications in the steps
  simp only [LinearMap.comp_apply] at step_l step_r
  -- Now step_l : J_reg ((ρ_reg b)(J_reg_inv x)) = x * star b
  -- And step_r : J_reg ((ρ_reg b)(J_reg_inv ((ρ_reg a) x))) = (ρ_reg a x) * star b
  rw [h_reg, step_l, step_r, h_reg, mul_assoc]

/-! ## §6  J-compatibility implies commutativity via `rep_preserves_comm`

If additionally `a * star b = star b * a` holds in `A` (true for commutative subalgebras, e.g. the
`ℂ` factor of `AFinite`), then `h_bimod` follows from J-compatibility + `rep_preserves_comm`.
-/

/-- When `a * star b = star b * a` (commuting elements), J-compatibility implies the full
order-zero axiom via `rep_preserves_comm`. Sufficient for the `ℂ` factor of `AFinite`. -/
theorem j_compatible_bimod
    [Star A] [StarRing A]
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (J_HF J_HF_inv : M →ₗ[R] M)
    (hJ : J_compatible ρ J_HF J_HF_inv)
    (a b : A)
    (h_comm : a * star b = star b * a) :
    ρ a ∘ₗ (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) =
    (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) ∘ₗ ρ a := by
  rw [hJ b]
  exact rep_preserves_comm ρ a (star b) h_comm

/-! ## §7  Summary

| Theorem                  | Hypotheses                                |
|--------------------------|-------------------------------------------|
| `rep_preserves_comm`     | `a * b = b * a`                           |
| `spinor_order_zero`      | `hJ` and `h_bimod`                        |
| `regular_rep_order_zero` | `J` in the right-action form              |
| `j_compatible_bimod`     | `hJ` and `a * star b = star b * a`        |

For the finite triple: `bimod_order_zero` and `order_zero_of_JRealStructure` in `SpinorBimodule.lean`; the embeddings
`piWeak`, `piColour` in `WeakColour.lean`; order one in `OrderOne.lean`.
-/

end Compatibility.NCG
