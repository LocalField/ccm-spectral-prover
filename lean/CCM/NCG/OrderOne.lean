import CCM.NCG.SpinorBimodule
import CCM.NCG.Commutator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis

/-!
# NCG/OrderOne — the order-one condition, and the proof that it is not vacuous

Session **N-S1**. Build spec: `Formalization/References/order_one_blueprint.md`.
Governing map: `Formalization/Concept_Maps/Connes_SM_Map.md` rev 1 §2.

`NCG/SpinorBimodule.lean` proved `bimod_order_zero` for **every** pair of embeddings
`π, π' : AFinite →ₐ[ℝ] M₄(ℂ)` — the proof is `mul_assoc` and never inspects the embeddings. So the
weak/colour assignment provably carries no order-zero content, and the strand's headline is that
**order-0 is generic and order-1 is the selector**.

Half of that sentence was a theorem. This file discharges the other half: §4 exhibits embeddings
and a `D` for which order-zero holds (it always does) and **order-one fails**. Without that, "the
selector" is decoration sitting next to proved theorems, inheriting credibility it has not earned.

## The real-structure side `[G]`

The conjugated slot below is `bimodR π' b` — the **right** action, i.e. the opposite-algebra
representation that `SpinorBimodule.JRealStructure` identifies with `J ρ(b)* J⁻¹`.

It is **not** `J ∘ₗ bimodL π b ∘ₗ J_inv` with a left-action hypothesis. `Spinor.lean`'s
`J_compatible` states that (wrong) form, it still compiles, and it will autocomplete — but forcing
the conjugated operator into the left action is exactly what manufactured the retired `h_bimod`
contract. See `Spinor.lean` §3 ⚠ CORRECTION and `Connes_SM_Map.md` §6.

## What the structure theorem says

For a **two-sided** multiplication `D : x ↦ d₁ * x * d₂`, the order-one double bracket is computed
in closed form by `orderOne_bracket_twoSided`:

    ringCommutator (ringCommutator D (bimodL π a)) (bimodR π' b)
      =  (x ↦ ringCommutator d₁ (π a) * x * ringCommutator (π' b) d₂)

(This display used `⁅·,·⁆` until 2026-07-31. It is written out because that notation is a trap
here — see the `[G]` two sections down. A docstring that shows the forbidden spelling is how the
next session reaches for it.)

Three consequences:

* order-one is **free** for any `D` acting on one side only (§2), and
* order-one bites **exactly** on the two-sided part of `D` — the part that mixes the left and right
  actions. In the physical triple that is the off-diagonal Yukawa block, which is where the Higgs
  comes from under inner fluctuations `D ↦ D + A + JAJ⁻¹`. The Lean structure theorem and the
  physics reading agree about *which piece of `D_F`* carries the content. `[∥]` on the physics
  sentence, `[LB]` on the bracket computation.
* the failure condition is a **commutant** condition, which is the tractable route to N3 (§5).

## Why `ringCommutator` and not `⁅·,·⁆` `[G]` — a compile-pass finding, 2026-07-31

**Do not write `⁅f, g⁆` for endomorphisms of `HFBlock`.** The notation resolves to the *wrong*
bracket. On `HFBlock →ₗ[ℝ] HFBlock` instance synthesis fails outright; on the `Module.End ℝ HFBlock`
spelling it *succeeds* — via `LinearMap.instLieRingModule.toBracket`, which is the **action** bracket
of an endomorphism on its module, not the ring commutator. `Ring.lie_def` then has nothing to
rewrite and the proof dies with a confusing "no occurrence of the pattern `⁅?x, ?y⁆`".

The silent-success case is the dangerous one: the file elaborates further than it should before
failing. So this file uses `Commutator.ringCommutator` (`a * b - b * a`, on the `Module.End.instRing`
instance) throughout, at both the endomorphism and the matrix level. `ringCommutator_eq_lie` remains
the migration hook if Mathlib's instance picture changes. This is exactly the infrastructure role
`NCG/Commutator.lean` was staged for.

## Scope `[G]`

`D` is unconstrained here — no self-adjointness, no oddness w.r.t. `γ_F`, no `J`-sign relation.
Those belong to `D_F` (N-S4). Order-one is a standalone condition on `D`, and the entire point of
§4 is that it can be violated by an operator with no physical pretension. Likewise `π, π'` stay
universally quantified everywhere except §4; the weak/colour assignment is N-S3.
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
`order_zero_of_JRealStructure` does. Stating it this way keeps order-zero and order-one sharing
**one** real-structure interface — which is the structural guard against the two drifting apart
again. The drift between `J_compatible` and `regular_rep_order_zero` inside a single file is what
produced `h_bimod`. -/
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

/-! ## §2  The structure theorem

Everything in this section is `mul_assoc`-grade. The content is the closed form. -/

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
is again a left multiplication, and left multiplications always commute with right multiplications
— which is `bimod_order_zero` one rung down. -/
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

/-! ## §3  Faithfulness

The one piece of genuine work. Everything else in the file is bracket bookkeeping.

Grepped the pin before hand-rolling (CORE_MANDATES #7): `LinearMap.mulLeftRight` exists at
`Mathlib/Algebra/Module/LinearMap/Defs.lean`, and `Matrix.single` carries `single_mul_apply_same`,
`mul_single_apply_same`, `mul_single_apply_of_ne`, `single_mul_mul_single`. `AlgHom.mulLeftRight`
plus the `IsAzumaya (Matrix n n R)` instance would give an abstract route via injectivity on
`A ⊗ Aᵒᵖ`; it was **not** taken, because it trades an elementary matrix-unit computation for a
dependency on which Azumaya lemmas landed at this pin. -/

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

The forward direction is the load-bearing one. Note the trap it avoids: `A ≠ 0` and `B ≠ 0` does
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

/-! ## §4  N2 — order-one is not vacuous

The gate. Split into a robust conditional (`not_isOrderOne_of_noncentral`) and a concrete input
(`piWitness`), so that a change of embedding touches only the input. -/

/-- **The failure criterion.** Order-one fails for the two-sided `D : x ↦ d₁ * x * d₂` as soon as
`d₁` fails to commute with some `π a` **and** `d₂` fails to commute with some `π' b`.

This is `orderOne_bracket_twoSided` plus §3, and it is the honest statement of what order-one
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

**`[G]` This carries no physical content.** It is not a weak/colour assignment and must never be
cited as one; those are N-S3. Making the witness physically meaningful is N3's job, and conflating
the two is the mis-pricing recorded in `Connes_SM_Map.md` §1a. -/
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

/-- Unfolding lemma for `piWitness`. Kept as a `simp` lemma so downstream proofs never have to
unfold the `AlgHom` structure by hand — that unfolding (`AlgHom.coe_mk`, `RingHom.coe_mk`, …) is
the most brittle step in this file and it should happen exactly once, here. -/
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

/-- **N2 — the gate. Order-one is not vacuous.**

There exist embeddings and a `D` on `HFBlock` for which order-zero holds — it always does,
`bimod_order_zero` — and order-one **fails**.

This is what licenses the strand's claim that order-0 is generic and order-1 is the selector.
Before this theorem, half that sentence was a theorem and the other half was decoration. -/
theorem not_isOrderOne_witness :
    ∃ (p p' : AFinite →ₐ[ℝ] HFBlock) (D : HFBlock →ₗ[ℝ] HFBlock), ¬ IsOrderOne p p' D := by
  refine ⟨piWitness, piWitness,
    LinearMap.mulLeftRight ℝ
      (Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ),
       Matrix.single (0 : Fin 4) (1 : Fin 4) (1 : ℂ)), ?_⟩
  exact not_isOrderOne_of_noncentral _ _ _ _ aWitness aWitness
    piWitness_lie_single_ne_zero piWitness_lie_single_ne_zero'

/-- Order-zero holds for the very same data, unconditionally. Stated next to N2 so the contrast is
in one place: **same embeddings, same carrier, order-zero passes and order-one fails.** -/
theorem orderZero_holds_for_witness (a b : AFinite) :
    bimodL piWitness a ∘ₗ bimodR piWitness b = bimodR piWitness b ∘ₗ bimodL piWitness a :=
  bimod_order_zero piWitness piWitness a b

/-! ## §5  N3 — sketch only, deliberately not attempted here

`not_isOrderOne_of_noncentral` reads as a **commutant** condition: `⁅d₁, π a⁆ = 0` for all `a` says
`d₁ ∈ π(AFinite)'`. So order-one on a two-sided `D` says each Yukawa-type term has one leg in the
commutant of the left embedding or the other leg in the commutant of the right one. That is a
finite commutant computation in `M₄(ℂ)`, and it is the tractable route to the selection statement.

**`[G]` State N3 as selection under a constraint, never as uniqueness.** "Selected by order-1
within the KO-dimension-6 irreducible finite geometries", not "the SM is the unique solution."
Chamseddine–Connes–van Suijlekom (2013) showed that *dropping* order-1 yields Pati–Salam
`SU(2)_R × SU(2)_L × SU(4)`, with the SM recovered by symmetry breaking and RG flow rather than by
axiom. The relaxation is definable and published. `Connes_SM_Map.md` §0 and §6 carry the fence.

## §6  Status ledger

| Claim                              | Status | Note                                       |
|------------------------------------|--------|--------------------------------------------|
| `IsOrderOne`                       | DEFINED| over `bimodL`/`bimodR`; no `J_compatible`  |
| `orderOne_bracket_twoSided`        | PROVED | the closed form                            |
| `isOrderOne_of_leftMul`/`rightMul` | PROVED | order-one free on one-sided `D`            |
| `mulLeftRight_eq_zero_iff`         | PROVED | faithfulness on `M₄(ℂ)`                    |
| `not_isOrderOne_of_noncentral`     | PROVED | the criterion — commutant condition        |
| `not_isOrderOne_witness`           | PROVED | **N2, the vacuity gate**                   |
| explicit `π, π'` (weak/colour)     | PROVED | **N-S3 landed 2026-07-31** — `NCG/WeakColour.lean`, `piWeak`/`piColour`. `piWitness` is still NOT this |
| `D_F` + self-adjointness, `γ_F`, `J`-sign | OPEN | N-S4                                  |
| N3 classification                  | OPEN   | §5; the commutant route is now *stated* — see below |

**⚠ UPDATE 2026-07-31 (N-S3).** §5's sketch — "order-one on a two-sided `D` says each Yukawa-type
term has one leg in the commutant … a finite commutant computation in `M₄(ℂ)`" — is no longer a
sketch. `NCG/WeakColour.lean` proves `isOrderOne_twoSided_iff`, the **iff**: order-one holds exactly
when `d₁ ∈ π(A_F)'` or `d₂ ∈ π'(A_F)'`. `not_isOrderOne_of_noncentral` is its contrapositive in one
direction; the other direction is the `∀a∀b (P a ∨ Q b) ↔ (∀a P a) ∨ (∀b Q b)` step, which is where
the independence of the two legs is used. N3 (classification) remains open and remains `[∥]`, but it
is now blocked on the *classification*, not on the characterisation.
-/

end Compatibility.NCG
