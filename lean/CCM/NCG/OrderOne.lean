import CCM.NCG.SpinorBimodule
import CCM.NCG.Commutator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis

/-!
# NCG/OrderOne — the order-one condition, and the proof that it is not vacuous

`NCG/SpinorBimodule.lean` proves `bimod_order_zero` for **every** pair of embeddings
`π, π' : AFinite →ₐ[ℝ] M₄(ℂ)`: the proof is `mul_assoc` and never inspects the embeddings. Order one is
different. §4 exhibits embeddings and a `D` for which order one **fails**.

## The real structure

The conjugated slot below is `bimodR π' b` — the **right** action, i.e. the opposite-algebra
representation that `SpinorBimodule.JRealStructure` identifies with `J ρ(b)* J⁻¹`.

## The structure theorem

For a **two-sided** multiplication `D : x ↦ d₁ * x * d₂`, the order-one double bracket is computed
in closed form by `orderOne_bracket_twoSided`:

    ringCommutator (ringCommutator D (bimodL π a)) (bimodR π' b)
      =  (x ↦ ringCommutator d₁ (π a) * x * ringCommutator (π' b) d₂)

Three consequences:

* order-one is **free** for any `D` acting on one side only (§2);
* order-one bites **exactly** on the two-sided part of `D` — the part that mixes the left and right
  actions;
* the failure condition is a **commutant** condition: `⁅d₁, π a⁆ = 0` for all `a` says that `d₁` commutes with
  `π(AFinite)`. `isOrderOne_twoSided_iff` (`WeakColour.lean`) is the exact statement: order one holds iff `d₁`
  commutes with the image of `π` or `d₂` with the image of `π'`.

## Why `ringCommutator` and not `⁅·,·⁆`

For endomorphisms of `HFBlock` the notation `⁅f, g⁆` does not mean the ring commutator (see `Commutator.lean`), so
this file uses `ringCommutator` (`a * b - b * a`) throughout, for endomorphisms and for matrices. In the docstrings
`⁅a, b⁆` is written for the ring commutator.

## Scope

`D` is unconstrained here — no self-adjointness, no oddness w.r.t. `γ_F`, no `J`-sign relation. `π, π'` are
universally quantified everywhere except §4; the weak/colour embeddings are in `WeakColour.lean`.
-/

namespace Compatibility.NCG

open Matrix

variable (π π' : AFinite →ₐ[ℝ] HFBlock)

/-! ## §1  The order-one condition -/

/-- **Connes' order-one condition**, over the explicit `HFBlock` bimodule of
`NCG/SpinorBimodule.lean`.

Compare `bimod_order_zero`, which is the *single* bracket and holds unconditionally. Order-one is
the double bracket, and §4 shows it does not. -/
def IsOrderOne (D : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : AFinite,
    ringCommutator (ringCommutator D (bimodL π a)) (bimodR π' b) = 0

/-- The `J`-flavoured form, obtained by rewriting with `JRealStructure` exactly as
`order_zero_of_JRealStructure` does. -/
theorem isOrderOne_conj_of_JRealStructure
    (D J J_inv : HFBlock →ₗ[ℝ] HFBlock)
    (hJ : JRealStructure π π' J J_inv)
    (h : IsOrderOne π π' D) (a b : AFinite) :
    ringCommutator (ringCommutator D (bimodL π a)) (J ∘ₗ bimodL π b ∘ₗ J_inv) = 0 := by
  -- Rewrite **backwards in the hypothesis**, not forwards in the goal. Both `rw [hJ b]` and
  -- `simp only [hJ b]` fail on the goal: the occurrence sits under `ringCommutator`'s
  -- `Module.End.instRing` instance argument, where the syntactic matcher will not follow.
  have hb := h a (star b)
  rwa [← hJ b] at hb

/-! ## §2  The structure theorem -/

/-- `mulLeftRight` is zero as soon as either leg is. -/
@[simp] theorem mulLeftRight_left_zero (d : HFBlock) :
    LinearMap.mulLeftRight ℝ ((0 : HFBlock), d) = 0 := by
  refine LinearMap.ext fun x => ?_; simp

/-- `mulLeftRight` is zero as soon as either leg is. -/
@[simp] theorem mulLeftRight_right_zero (d : HFBlock) :
    LinearMap.mulLeftRight ℝ (d, (0 : HFBlock)) = 0 := by
  refine LinearMap.ext fun x => ?_; simp

/-- Pure left multiplication is `mulLeftRight` with `1` on the right.

`LinearMap.ext`, not `ext` — `HFBlock` is a `Matrix`, so plain `ext` descends all the way to matrix
*entries* (`i✝ j✝`) and leaves a goal `simp` will not close. Stop at the vector level. Same below. -/
theorem bimodL_eq_mulLeftRight (a : AFinite) :
    bimodL π a = LinearMap.mulLeftRight ℝ (π a, (1 : HFBlock)) := by
  refine LinearMap.ext fun x => ?_
  show π a * x = π a * x * 1
  rw [mul_one]

/-- Pure right multiplication is `mulLeftRight` with `1` on the left. -/
theorem bimodR_eq_mulLeftRight (b : AFinite) :
    bimodR π' b = LinearMap.mulLeftRight ℝ ((1 : HFBlock), π' b) := by
  refine LinearMap.ext fun x => ?_
  show x * π' b = 1 * x * π' b
  rw [one_mul]

/-- **The structure theorem.** For a two-sided multiplication `D : x ↦ d₁ * x * d₂`, the order-one
double bracket is again a two-sided multiplication, by the two commutators:

    ⁅⁅D, bimodL π a⁆, bimodR π' b⁆  =  (x ↦ ⁅d₁, π a⁆ * x * ⁅π' b, d₂⁆)

Note the asymmetry in the bracket arguments — `⁅d₁, π a⁆` on the left and `⁅π' b, d₂⁆` on the
right. That is not a typo: the left action commutes `d₁` past `π a`, the right action commutes
`π' b` past `d₂`, and the two happen on opposite sides. -/
theorem orderOne_bracket_twoSided (d₁ d₂ : HFBlock) (a b : AFinite) :
    ringCommutator (ringCommutator (LinearMap.mulLeftRight ℝ (d₁, d₂)) (bimodL π a))
        (bimodR π' b)
      = LinearMap.mulLeftRight ℝ (ringCommutator d₁ (π a), ringCommutator (π' b) d₂) := by
  refine LinearMap.ext fun x => ?_
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.mulLeftRight_apply, bimodL, bimodR, L, R_op,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  noncomm_ring

/-- **Order-one is free for a left multiplication.** The inner bracket of two left multiplications
is again a left multiplication, and left multiplications always commute with right multiplications. -/
theorem isOrderOne_of_leftMul (d : HFBlock) :
    IsOrderOne π π' (LinearMap.mulLeftRight ℝ (d, (1 : HFBlock))) := by
  intro a b
  rw [orderOne_bracket_twoSided]
  simp [ringCommutator]

/-- **Order-one is free for a right multiplication.** Here the *inner* bracket already vanishes. -/
theorem isOrderOne_of_rightMul (d : HFBlock) :
    IsOrderOne π π' (LinearMap.mulLeftRight ℝ ((1 : HFBlock), d)) := by
  intro a b
  rw [orderOne_bracket_twoSided]
  simp [ringCommutator]

/-! ## §3  Faithfulness -/

/-- Sandwiching a matrix unit reads off a single product of entries:
`(A * single j k 1 * B) i l = A i j * B k l`. -/
theorem sandwich_single_apply
    (A B : HFBlock) (i j k l : Fin 4) :
    (A * Matrix.single j k (1 : ℂ) * B) i l = A i j * B k l := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single k]
  · rw [Matrix.mul_single_apply_same]
    simp
  · intro q _ hq
    -- `mul_single_apply_of_ne` takes the scalar `c` as its FIRST explicit argument
    -- (`c i j a b hbj M`), so five placeholders precede `hq`, not four.
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hq]
    simp
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **Faithfulness of the two-sided action on `M₄(ℂ)`.** `A · x · B` vanishes for every `x`
precisely when one of the legs vanishes.

For the forward direction, `A ≠ 0` and `B ≠ 0` does
**not** give `A * B ≠ 0`, so evaluating at `x = 1` is not enough. The witness has to be a matrix
unit `single j k 1` chosen from a nonzero entry of each leg. -/
theorem mulLeftRight_eq_zero_iff (A B : HFBlock) :
    LinearMap.mulLeftRight ℝ (A, B) = 0 ↔ A = 0 ∨ B = 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hA, hB⟩ := hc
    obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hA (by ext i j; simpa using hAll i j)
    obtain ⟨k, l, hkl⟩ : ∃ k l, B k l ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hB (by ext k l; simpa using hAll k l)
    have hx : LinearMap.mulLeftRight ℝ (A, B) (Matrix.single j k (1 : ℂ)) = 0 := by
      rw [h]; rfl
    rw [LinearMap.mulLeftRight_apply] at hx
    have := congrArg (fun M => M i l) hx
    simp only [sandwich_single_apply, Matrix.zero_apply] at this
    exact (mul_ne_zero hij hkl) this
  · rintro (rfl | rfl) <;> simp

/-! ## §4  Order one is not vacuous

A general criterion (`not_isOrderOne_of_noncentral`) and a concrete embedding (`piWitness`). -/

/-- **The failure criterion.** Order-one fails for the two-sided `D : x ↦ d₁ * x * d₂` as soon as
`d₁` fails to commute with some `π a` **and** `d₂` fails to commute with some `π' b`.

This is `orderOne_bracket_twoSided` plus §3, and it says what order-one
constrains: a *commutant* condition on each leg separately. -/
theorem not_isOrderOne_of_noncentral
    (d₁ d₂ : HFBlock) (a b : AFinite)
    (h₁ : ringCommutator d₁ (π a) ≠ 0) (h₂ : ringCommutator (π' b) d₂ ≠ 0) :
    ¬ IsOrderOne π π' (LinearMap.mulLeftRight ℝ (d₁, d₂)) := by
  intro h
  have hb := h a b
  rw [orderOne_bracket_twoSided] at hb
  rcases (mulLeftRight_eq_zero_iff _ _).1 hb with h' | h'
  · exact h₁ h'
  · exact h₂ h'

/-- A concrete unital `ℝ`-algebra embedding, used **only** to feed §4's existence statement.

It reads the `ℂ` summand of `AFinite` and places `c` in the first diagonal slot and `star c` in the
rest. That is the crudest available non-central embedding — non-central precisely because `star`
is `ℝ`-linear but not `ℂ`-linear, so the diagonal is not constant.

It carries no physical content: it is not a weak/colour assignment. Those are `piWeak` and `piColour`
(`WeakColour.lean`). -/
noncomputable def piWitness : AFinite →ₐ[ℝ] HFBlock where
  toFun a := Matrix.diagonal (fun i : Fin 4 => if i = 0 then a.1 else star a.1)
  map_one' := by
    have hv : (fun i : Fin 4 => if i = 0 then (1 : AFinite).1 else star (1 : AFinite).1)
        = fun _ : Fin 4 => (1 : ℂ) := by
      funext i; by_cases h : i = 0 <;> simp [h]
    rw [hv, Matrix.diagonal_one]
  map_mul' x y := by
    have hv : (fun i : Fin 4 => if i = 0 then (x * y).1 else star (x * y).1)
        = fun i : Fin 4 =>
            (if i = 0 then x.1 else star x.1) * (if i = 0 then y.1 else star y.1) := by
      funext i; by_cases h : i = 0 <;> simp [h, Prod.fst_mul, star_mul']
    rw [hv, ← Matrix.diagonal_mul_diagonal]
  map_zero' := by
    have hv : (fun i : Fin 4 => if i = 0 then (0 : AFinite).1 else star (0 : AFinite).1)
        = fun _ : Fin 4 => (0 : ℂ) := by
      funext i; by_cases h : i = 0 <;> simp [h]
    rw [hv, Matrix.diagonal_zero]
  map_add' x y := by
    have hv : (fun i : Fin 4 => if i = 0 then (x + y).1 else star (x + y).1)
        = fun i : Fin 4 =>
            (if i = 0 then x.1 else star x.1) + (if i = 0 then y.1 else star y.1) := by
      funext i; by_cases h : i = 0 <;> simp [h, Prod.fst_add, star_add]
    rw [hv, ← Matrix.diagonal_add]
  commutes' r := by
    have hv : (fun i : Fin 4 => if i = 0 then (algebraMap ℝ AFinite r).1
          else star (algebraMap ℝ AFinite r).1)
        = fun _ : Fin 4 => (algebraMap ℝ ℂ r) := by
      funext i
      by_cases h : i = 0 <;>
        simp [h, Prod.algebraMap_apply, Complex.coe_algebraMap,
          Complex.conj_ofReal]
    rw [hv, Matrix.algebraMap_eq_diagonal]
    rfl

/-- Unfolding lemma for `piWitness`. -/
@[simp] theorem piWitness_apply (a : AFinite) :
    piWitness a = Matrix.diagonal (fun i : Fin 4 => if i = 0 then a.1 else star a.1) := rfl

/-- The element of `AFinite` whose `ℂ`-component is `i`. The only thing asked of it is that its
first coordinate is not real. -/
noncomputable def aWitness : AFinite := (Complex.I, 0, 0)

@[simp] theorem aWitness_fst : (aWitness).1 = Complex.I := rfl

/-- The `(0,1)` entry of `E₀₁ · piWitness a`, which reads the **second** diagonal slot. -/
private theorem single_mul_piWitness_apply (a : AFinite) :
    (Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ) * piWitness a) (0 : Fin 4) (1 : Fin 4)
      = star a.1 := by
  rw [piWitness_apply, Matrix.single_mul_apply_same, Matrix.diagonal_apply_eq]
  simp

/-- The `(0,1)` entry of `piWitness a · E₀₁`, which reads the **first** diagonal slot. -/
private theorem piWitness_mul_single_apply (a : AFinite) :
    (piWitness a * Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ)) (0 : Fin 4) (1 : Fin 4)
      = a.1 := by
  rw [piWitness_apply, Matrix.mul_single_apply_same, Matrix.diagonal_apply_eq]
  simp

/-- `piWitness` has non-central image: it fails to commute with the matrix unit `E₀₁`.

The `(0,1)` entry of the commutator is `star c - c`, which at `c = i` is `-2i ≠ 0`. This is exactly
where the embedding's `ℝ`-linear-but-not-`ℂ`-linear character does the work. -/
theorem piWitness_lie_single_ne_zero :
    ringCommutator (Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ)) (piWitness aWitness) ≠ 0 := by
  intro h
  have hE := congrArg (fun M => M (0 : Fin 4) (1 : Fin 4)) h
  simp only [ringCommutator, Matrix.sub_apply, Matrix.zero_apply,
    single_mul_piWitness_apply, piWitness_mul_single_apply, aWitness_fst] at hE
  -- `hE : star I - I = 0`, i.e. `-I - I = 0`
  norm_num [Complex.conj_I, Complex.ext_iff] at hE

/-- Mirror statement, with the legs in the order the right slot of §4 needs. Same entry, opposite
sign: `c - star c`, which at `c = i` is `2i ≠ 0`. -/
theorem piWitness_lie_single_ne_zero' :
    ringCommutator (piWitness aWitness) (Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ)) ≠ 0 := by
  intro h
  have hE := congrArg (fun M => M (0 : Fin 4) (1 : Fin 4)) h
  simp only [ringCommutator, Matrix.sub_apply, Matrix.zero_apply,
    single_mul_piWitness_apply, piWitness_mul_single_apply, aWitness_fst] at hE
  -- `hE : I - star I = 0`
  norm_num [Complex.conj_I, Complex.ext_iff] at hE

/-- **Order-one is not vacuous.**

There exist embeddings and a `D` on `HFBlock` for which order-zero holds — it always does,
`bimod_order_zero` — and order-one **fails**. -/
theorem not_isOrderOne_witness :
    ∃ (p p' : AFinite →ₐ[ℝ] HFBlock) (D : HFBlock →ₗ[ℝ] HFBlock), ¬ IsOrderOne p p' D := by
  refine ⟨piWitness, piWitness,
    LinearMap.mulLeftRight ℝ
      (Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ),
       Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ)), ?_⟩
  exact not_isOrderOne_of_noncentral _ _ _ _ aWitness aWitness
    piWitness_lie_single_ne_zero piWitness_lie_single_ne_zero'

/-- Order-zero holds for the very same data, unconditionally. The contrast with
`not_isOrderOne_witness`: **same embeddings, same carrier, order-zero passes and order-one fails.** -/
theorem orderZero_holds_for_witness (a b : AFinite) :
    bimodL piWitness a ∘ₗ bimodR piWitness b = bimodR piWitness b ∘ₗ bimodL piWitness a :=
  bimod_order_zero piWitness piWitness a b

/-! ## §5  What this file does not say

`not_isOrderOne_of_noncentral` is one direction; the characterisation is `isOrderOne_twoSided_iff` in
`WeakColour.lean`.

Order one selects within a class of geometries; it does not make the Standard Model the unique solution.
Dropping it gives a Pati–Salam model with gauge group `SU(2)_R × SU(2)_L × SU(4)`
(Chamseddine–Connes–van Suijlekom, 2013). -/

end Compatibility.NCG
