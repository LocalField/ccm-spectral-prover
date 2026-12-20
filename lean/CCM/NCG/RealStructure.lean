import CCM.NCG.Grading
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # RealStructure — the KO signs, and why there are only **two** of them here

N-S4's remaining clauses are the real-structure relations: `J² = ε`, `JD = ε′DJ`, and the
`γ`-relation. This file states them, derives what is derivable, and records the negatives the
carrier forces.

**Separate file, deliberately.** These relations take `(J, D, γ_F)` and **no algebra**. Folding them
into `SpinorBimodule.JRealStructure` would force `order_zero_of_JRealStructure` and
`isOrderOne_conj_of_JRealStructure` to carry `γ` data they never use, and would cost
`bimod_order_zero` its "free for *every* pair of embeddings" genericity — the property that makes
order-zero the calibration rung and order-one the selector.

## The two findings

**1. The `γ`-relation belongs in the *conjugation* slot, and there it has no sign (§5).**
`Jγ_F = ε″γ_FJ` is unstatable here: `conjTransposeJ_no_gamma_sign` proves the natural antilinear
involution satisfies it for **no** real `s`. That is not a defect of `J`. `γ_F` is a **left**
multiplication and conjugation by `J` turns a left action into a **right** one — precisely what
`JRealStructure` already says — so `Jγ_FJ⁻¹` is a *right* multiplication and can never be `±` a left
one unless `γ` is central, which `diag(1,1,−1,−1)` is not. The honest form is

    J ∘ₗ γ_F ∘ₗ J⁻¹  =  R_op γ

and for `conjTransposeJ` it holds **on the nose**: `Jγ J⁻¹ x = (g xᴴ)ᴴ = x gᴴ = x g`, by
`chiralityMatrix_isHermitian` (`Grading` §6). This is the same move `JRealStructure` made, one level
up — `J_compatible` put the conjugated operator in the wrong slot and manufactured `h_bimod`;
`Jγ = ε″γJ` is that error again.

**2. `ε″` is therefore not a parameter, and the KO *triple* does not survive this carrier.**
Once the relation lands in the right action there is nothing for a sign to parameterise. `ε` and
`ε′` remain genuine — both sides of `J² = ε` and `JD = ε′DJ` live in the *same* slot — but `ε″` does
not. `IsKORealStructure` below therefore takes **two** signs, not three.

`[G]` **Do not inherit KO-dimension 6 by analogy.** `(1,1,−1)` is the Connes–Chamseddine finite
geometry, whose algebra is `ℂ ⊕ ℍ ⊕ M₃(ℂ)`. Our carrier is `M₄(ℂ)` with `AFinite` *embedded* in it.
Same name, different object — CORE_MANDATES #8. Which KO-dimension applies here is recorded, not
imported — and per finding 2 the usual bookkeeping does not even have the right number of slots.

`[G]` **The tempting escape is a two-sided grading `γ̃ x = g x g`, and it is not free.** It restores
the commutation form (`J γ̃ J⁻¹ = γ̃`) and oddness survives (`g E₀₂ g = −E₀₂`, likewise for
`yukawaBlockSym`), so `Grading` §2–§4a would carry over. But `γ̃` commutes with `R_op b` only when
`g b g = b`, so `Grading` §5's **free** evenness of the right action becomes a **constraint on `π′`**
— the colour embedding would have to be chirality-blind on the column index. That may be true and
even desirable, but it is **content**, and adopting `γ̃` merely to keep `ε″` alive would be choosing
the familiar formalism over the carrier. The physical reading runs the other way: rows carry
weak/chirality, columns carry lepton+colour, colour indices do not carry chirality — so the grading
*is* one-sided, and the missing `ε″` is telling the truth.
-/

namespace Compatibility.NCG

open Matrix
open scoped ComplexOrder

/-! ## §1  Signs -/

/-- A sign: `+1` or `−1`. -/
def IsSign (ε : ℝ) : Prop := ε = 1 ∨ ε = -1

theorem IsSign.mul_self {ε : ℝ} (h : IsSign ε) : ε * ε = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-! ## §2  The pairing

`⟪a,b⟫ = tr(aᴴb)` — definitionally `FiniteDim.ArakiFiniteDim.frobInner`, written out here rather
than imported so the NCG strand does not acquire the whole FiniteDim entropy tower as a dependency
for one definition. The two agree by `rfl`, so either may be cited. -/

/-- The Frobenius pairing. -/
noncomputable def frobPair (a b : HFBlock) : ℂ := (aᴴ * b).trace

/-- Nondegeneracy, from the pin's `Matrix.trace_conjTranspose_mul_self_eq_zero_iff` — found by
searching for the *structure* `trace (vᴴ * v) = 0 → v = 0`, not for a Frobenius-flavoured name. -/
theorem frobPair_self_eq_zero_iff (v : HFBlock) : frobPair v v = 0 ↔ v = 0 :=
  Matrix.trace_conjTranspose_mul_self_eq_zero_iff

theorem frobPair_smul_left (z : ℂ) (a b : HFBlock) :
    frobPair (z • a) b = (starRingEnd ℂ) z * frobPair a b := by
  simp [frobPair, Matrix.conjTranspose_smul, Matrix.trace_smul, smul_eq_mul]

theorem frobPair_sub_left (a a' b : HFBlock) :
    frobPair (a - a') b = frobPair a b - frobPair a' b := by
  simp [frobPair, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

/-! ## §3  The predicate — two signs, and antiunitarity rather than antilinearity

`antilinear` is **not** a field: it is derivable from antiunitarity plus the invertibility `J_sq`
already supplies (§4). Stating a derived relation as an axiom is exactly what `commute_gammaF_sq`'s
docstring warns against, and it is what lets degenerate inhabitants through. -/

/-- **A real structure with declared KO signs — two of them.** -/
structure IsKORealStructure (ε ε' : ℝ) (J D : HFBlock →ₗ[ℝ] HFBlock) : Prop where
  /-- `J` is **antiunitary**, in conjugation form. Antilinearity is *derived*, not assumed. -/
  antiunitary : ∀ a b : HFBlock, frobPair (J a) (J b) = star (frobPair a b)
  sign_eps : IsSign ε
  sign_eps' : IsSign ε'
  /-- `J² = ε`. -/
  J_sq : J * J = ε • 1
  /-- `JD = ε′DJ`. -/
  J_D : J * D = ε' • (D * J)
  /-- `J γ_F J⁻¹ = R_op γ`, with `J⁻¹ = ε • J` substituted. **No sign appears.** -/
  J_gamma_conj : J * gammaF * J = ε • R_op (R := ℝ) chiralityMatrix

variable {ε ε' : ℝ} {J D : HFBlock →ₗ[ℝ] HFBlock}

/-- `J⁻¹ = ε • J`. -/
theorem J_mul_smul_self (h : IsKORealStructure ε ε' J D) : J * (ε • J) = 1 := by
  rw [mul_smul_comm, h.J_sq, smul_smul, h.sign_eps.mul_self, one_smul]

theorem J_surjective (h : IsKORealStructure ε ε' J D) : Function.Surjective J := fun w =>
  ⟨(ε • J) w, congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f w) (J_mul_smul_self h)⟩

/-! ## §4  Derived consequences -/

/-- **`J` commutes with `D²` — derived, not assumed.**

Contrast `commute_gammaF_sq`: `γ_F` commutes with `D²` because `D` is **odd** (two sign flips
cancel); `J` commutes with `D²` because **`ε′² = 1`** (the same sign twice). Same conclusion,
different reasons, and neither is a structure field. -/
theorem commute_J_sq (h : IsKORealStructure ε ε' J D) : Commute J (D * D) := by
  have hs : ε' * ε' = 1 := h.sign_eps'.mul_self
  show J * (D * D) = (D * D) * J
  calc J * (D * D) = (J * D) * D := rfl
    _ = (ε' • (D * J)) * D := by rw [h.J_D]
    _ = ε' • ((D * J) * D) := by rw [smul_mul_assoc]
    _ = ε' • (D * (J * D)) := rfl
    _ = ε' • (D * (ε' • (D * J))) := by rw [h.J_D]
    _ = ε' • (ε' • (D * (D * J))) := by rw [mul_smul_comm]
    _ = (ε' * ε') • (D * (D * J)) := by rw [smul_smul]
    _ = (D * D) * J := by rw [hs, one_smul]; rfl

/-- **`J` is antilinear — derived.** The field that does *not* need to be an axiom: it follows from
`antiunitary` plus invertibility. The difference pairs to zero against everything in the range of
`J`, which by surjectivity is everything, and `frobPair` is nondegenerate. -/
theorem antilinear_of_antiunitary (h : IsKORealStructure ε ε' J D) (z : ℂ) (a : HFBlock) :
    J (z • a) = (starRingEnd ℂ) z • J a := by
  set v : HFBlock := J (z • a) - (starRingEnd ℂ) z • J a with hv
  have hzero : ∀ w : HFBlock, frobPair v w = 0 := by
    intro w
    obtain ⟨b, rfl⟩ := J_surjective h w
    simp only [hv, frobPair_sub_left, h.antiunitary, frobPair_smul_left, starRingEnd_apply]
    simp [star_mul', mul_comm]
  have hz : v = 0 := (frobPair_self_eq_zero_iff v).mp (hzero v)
  rwa [hv, sub_eq_zero] at hz

/-- The conjugated grading acts on the **right**, pointwise — the content of `J_gamma_conj`. -/
theorem J_gamma_apply (h : IsKORealStructure ε ε' J D) (x : HFBlock) :
    J (gammaF (J x)) = ε • (x * chiralityMatrix) := by
  have hx := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f x) h.J_gamma_conj
  simpa [R_op] using hx

/-! ## §5  The witness -/

/-- The `(0,0)` probe matrix. -/
noncomputable def e00 : HFBlock := !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The natural antilinear involution on `M₄(ℂ)`: conjugate transpose. -/
noncomputable def conjTransposeJ : HFBlock →ₗ[ℝ] HFBlock where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' r x := by
    ext i j
    simp [Matrix.conjTranspose_apply]

@[simp] theorem conjTransposeJ_apply (x : HFBlock) : conjTransposeJ x = xᴴ := rfl

theorem conjTransposeJ_sq : conjTransposeJ * conjTransposeJ = (1 : ℝ) • 1 := by
  refine LinearMap.ext fun x => ?_
  show (xᴴ)ᴴ = _
  simp

/-- Antiunitary, by trace cyclicity: `⟪Ja,Jb⟫ = tr(a bᴴ)` and `star ⟪a,b⟫ = tr(bᴴa)`. The same
witness discharges the antiunitarity field, so nothing is lost by dropping `antilinear`. -/
theorem conjTransposeJ_antiunitary (a b : HFBlock) :
    frobPair (conjTransposeJ a) (conjTransposeJ b) = star (frobPair a b) := by
  simp only [frobPair, conjTransposeJ_apply, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.trace_mul_comm _ _

/-- **The `γ`-relation in the slot it fits — and it holds on the nose, with no sign.**
`Jγ J⁻¹ x = (g xᴴ)ᴴ = x gᴴ = x g`, the last step being `chiralityMatrix_isHermitian`. -/
theorem conjTransposeJ_gamma_conj :
    conjTransposeJ * gammaF * conjTransposeJ = (1 : ℝ) • R_op (R := ℝ) chiralityMatrix := by
  refine LinearMap.ext fun x => ?_
  show (chiralityMatrix * xᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, chiralityMatrix_isHermitian]
  simp [R_op, LinearMap.mulRight_apply]

/-- The **commutation** form fails for every sign. With `conjTransposeJ_gamma_conj` beside it, this
now reads as *"the commutation form is unstatable on this carrier"*, not as a defect of `J`. -/
theorem conjTransposeJ_no_gamma_sign (s : ℝ) :
    conjTransposeJ * gammaF ≠ s • (gammaF * conjTransposeJ) := by
  intro hc
  have key : ∀ x : HFBlock, (chiralityMatrix * x)ᴴ = s • (chiralityMatrix * xᴴ) := by
    intro x
    have hx := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f x) hc
    simpa [gammaF, L] using hx
  have h1 := congrFun (congrFun (key e00) 0) 0
  have hs1 : (s : ℂ) = 1 := by
    simpa [e00, chiralityMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h1.symm
  have h2 := congrFun (congrFun (key yukawaBlock) 2) 0
  have hs2 : -(s : ℂ) = 1 := by
    simpa [yukawaBlock, chiralityMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply] using h2.symm
  rw [hs1] at hs2
  norm_num at hs2

/-! ## §6  Self-adjointness — a prerequisite, not a preference

Three reasons it comes before inner fluctuations, in increasing force:

1. **Fluctuations are not statable without it.** `D ↦ D + 𝔸 + ε′·J𝔸J⁻¹` has that form *because*
   the `J𝔸J⁻¹` term is what keeps the fluctuated operator self-adjoint and real-structure
   compatible, given `𝔸 = Σ aᵢ⁅D,bᵢ⁆` self-adjoint. The formula presupposes self-adjointness of `D`
   **and** `J` with its sign `ε′`. Writing it first means writing a definition whose correctness
   conditions do not yet exist — which is how `J_compatible` landed in the left action.
2. **The Gibbs consumers demand Hermitian by signature.** `gibbs_isEpsKMSOn_zero`,
   `gibbs_isEpsKMSOn` and `matLog_gibbs` all take `(hH : H.IsHermitian)`. So `H = D²` reaches
   `FiniteDim_Model_Construction` §5's loss only if `D²` is Hermitian, which needs `D` self-adjoint.
   §2 and §5 are otherwise two halves that do not connect — and §5 is the loss for the model.
3. **§7 already ruled on §3.** "Build §1, §2, §4, §5, §6. **Leave §3 open.**" Inner fluctuations
   *are* §3, and the first run's `D`-eigenvalue log decides whether the channel is needed at all.
   Per CCvS 2013 it is not free-standing either: drop order-one and the fluctuation acquires a
   quadratic term, so the clean linear channel exists only as a consequence of §1.

Stated as a **pairing identity** rather than via an `Inner` instance and `LinearMap.adjoint`,
mirroring `ArakiFiniteDim` §5's "adjoints with no twist" shape — and keeping off a
typeclass-inference fight that buys nothing. -/

/-- Self-adjointness against the Frobenius pairing. -/
def IsSelfAdjointWrtFrob (T : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : HFBlock, frobPair (T a) b = frobPair a (T b)

/-- `[G]` **`J`'s condition is NOT this shape.** `J` is *anti*linear, so `frobPair (J a) b =
frobPair a (J b)` is the **wrong** condition for it; the right one is antiunitarity,
`frobPair (J a) (J b) = star (frobPair a b)` — the `antiunitary` field of `IsKORealStructure`.
Writing `J`'s condition in the `D`-shaped mould is a conjugation slip that survives typechecking
and then makes a downstream lemma look unprovable. -/
theorem isSelfAdjointWrtFrob_L {X : HFBlock} (hX : _root_.Matrix.IsHermitian X) :
    IsSelfAdjointWrtFrob (L (R := ℝ) X) := by
  intro a b
  show ((X * a)ᴴ * b).trace = (aᴴ * (X * b)).trace
  rw [Matrix.conjTranspose_mul, hX, Matrix.mul_assoc]

/-- The right leg too — which is where self-adjointness differs from oddness (see §6a). -/
theorem isSelfAdjointWrtFrob_R_op {Y : HFBlock} (hY : _root_.Matrix.IsHermitian Y) :
    IsSelfAdjointWrtFrob (R_op (R := ℝ) Y) := by
  intro a b
  show ((a * Y)ᴴ * b).trace = (aᴴ * (b * Y)).trace
  rw [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- **Operator-level self-adjointness of `γ_F`** — the upgrade `Grading` §6 explicitly anticipated,
now discharged without importing the FiniteDim tower. -/
theorem isSelfAdjointWrtFrob_gammaF : IsSelfAdjointWrtFrob gammaF :=
  isSelfAdjointWrtFrob_L chiralityMatrix_isHermitian

/-- The nondegenerate Yukawa witness is self-adjoint as an operator. -/
theorem isSelfAdjointWrtFrob_yukawaSym :
    IsSelfAdjointWrtFrob (L (R := ℝ) yukawaBlockSym) :=
  isSelfAdjointWrtFrob_L yukawaBlockSym_isHermitian

/-! ### §6a  `[G]` Oddness and self-adjointness constrain **different** legs

`Grading` §7 proves oddness of a two-sided `D : x ↦ d₁ x d₂` constrains the **left leg only**.
Self-adjointness, via the two lemmas above, constrains **both** — `d₁` and `d₂` each Hermitian. So
the two are not parallel, and the two-sided form is not decorative: it is where the **right leg
first acquires any constraint at all**.

Do not read `left_anticommute_of_isOddWrtGammaF` as "the right leg is free". It is free *of
oddness*, and not free once self-adjointness is imposed. -/

/-! ## §7  A bundled Dirac candidate — three of N-S4's four legs, inhabited -/

/-- Three of the four N-S4 legs, bundled: odd with respect to the grading, self-adjoint, and with
**nondegenerate square** (so `H = D²` does not collapse to the tracial case). The fourth leg — the
`J`-relation — is `IsKORealStructure`, and it is deliberately *not* folded in: it takes `J`, this
does not. -/
structure IsDiracCandidate (D : HFBlock →ₗ[ℝ] HFBlock) : Prop where
  odd : IsOddWrtGammaF D
  selfAdjoint : IsSelfAdjointWrtFrob D
  sq_ne_zero : D * D ≠ 0

/-- **Inhabited.** `yukawaBlockSym = E₀₂ + E₂₀` satisfies all three at once. Note it is exactly the
*nondegenerate* witness of `Grading` §4a that does this — `yukawaBlock = E₀₂` would fail the third
leg, which is why the two witnesses are kept apart. -/
theorem isDiracCandidate_yukawaSym : IsDiracCandidate (L (R := ℝ) yukawaBlockSym) where
  odd := isOddWrtGammaF_yukawaSym
  selfAdjoint := isSelfAdjointWrtFrob_yukawaSym
  sq_ne_zero := by
    intro hc
    have h1 := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f (1 : HFBlock)) hc
    simp only [Module.End.mul_apply, L, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      Matrix.mul_one] at h1
    exact yukawaBlockSym_sq_ne_zero h1

/-! ## §8  `JRealStructure piWeak piColour` is uninhabitable — for **every** `J` `[LB]`

This closes the flag raised when §5 landed: `JRealStructure` has **no inhabitation witness anywhere
in the tree**, so `order_zero_of_JRealStructure` and `isOrderOne_conj_of_JRealStructure` are both
proved conditional on a hypothesis nothing satisfies. For the *physical* pair the answer is now
definite, and it is negative.

⚠ **Correction 2026-12-15.** A witness now exists, for every `π`: `(π, piOp π)` with
`J = J_inv = conjTransposeJ` (`jRealStructure_conjTransposeJ`, `JCoherence.lean`). The `JRealStructure`
hypothesis of the two theorems above is satisfiable.

**Two routes to it, and the cheap one is stronger.**

*The invariant route (`[∥]`, the informative form).* Read the condition as conjugation:
`Φ(T) := J ∘ T ∘ J⁻¹` is an ℝ-linear bijection of `End_ℝ(HFBlock)`, so it carries
`span{L (π b)}` **onto** `span{R_op (π' (star b))}`; `star` is a bijection of `AFinite`, and `L`,
`R_op` are injective ℝ-linear. Hence a *necessary condition* on any pair admitting a real structure:

    finrank ℝ (range π)  =  finrank ℝ (range π')

Here `range piWeak` is `ℂ ⊕ ℍ` = **6** real dimensions (`piWeak` is blind to the `M₃(ℂ)` summand)
and `range piColour` is `ℂ ⊕ M₃(ℂ)` = **20** (blind to `ℍ`). `6 ≠ 20`. This form is the useful one
because it says which pairs *could* work, not merely that this one does not — but it needs `J`
invertible, and see the `[G]` below on why that is not currently available.
⚠ **2026-12-15:** now proved, `finrank_range_eq_of_JRealStructure` (`JCoherence.lean`); see the correction
under the `[G]`.

*The kernel route (`[LB]`, proved below).* Cheaper, and it needs **no hypothesis on `J` or `J_inv`
whatsoever** — not even that they are inverse. `piWeak` kills the `M₃(ℂ)` summand
(`piWeak_colour_blind`) while `piColour` does not, so at `b = (0,0,m)` the left side is
`J ∘ 0 ∘ J_inv = 0` and the right side is a nonzero right multiplication. Composition with the zero
map is zero regardless of what `J` is.

`[G]` **Coherence gap in `JRealStructure`, and it is why the cheap route is the one proved.**
`JRealStructure` takes `J` and `J_inv` as two **independent** arguments with **no clause relating
them** — nothing says `J ∘ₗ J_inv = 1`. So `J_inv` is a suggestive name, not a fact, and the
invariant route above cannot be stated without adding invertibility as a hypothesis.
`IsKORealStructure.J_sq` *does* supply invertibility, but for a `J` not yet identified with
`JRealStructure`'s. Those two `J`s want to be the same object. The kernel route sidesteps the gap
entirely, which is why it is the one carrying the `[LB]`.

⚠ **Correction 2026-12-15: the gap is in the syntax, not the content.** No *separate* clause relates
`J` and `J_inv`, but the clause itself at `b = 1` reads `J ∘ₗ J_inv = 1` (`π`, `π'` are unital), and
`HFBlock` is finite-dimensional, so `J_inv ∘ₗ J = 1` as well (`comp_inv_eq_id_of_JRealStructure`,
`inv_comp_eq_id_of_JRealStructure`, `JCoherence.lean`). The invariant route is therefore a theorem for
the definition as it stands (`finrank_range_eq_of_JRealStructure`), and it gives a second proof of this
section's result (`not_JRealStructure_piWeak_piColour_of_finrank`). The kernel route keeps its `[LB]`:
it is still the cheaper one.

`[D]` **What it means — held at medium confidence.** The invariant says a real structure forces `π`
and `π′` to have isomorphic images. That is exactly the particle/antiparticle doubling of Connes'
finite geometry: `J` exchanges two *isomorphic* halves, and `H_F` is built as `A ⊕ A°` for that
reason. A single `M₄(ℂ)` with weak on rows and colour on columns has no two isomorphic halves to
exchange — **the asymmetry that makes `WeakColour`'s order-one result content is the same asymmetry
that blocks `J`.** So the fork is:

* **(a)** the `J`-leg lives on a *different* pair `(π, π′_J)`, and then the real structure and the
  weak/colour order-one content run on **different pairs** — which must be said out loud now rather
  than discovered later; or
* **(b)** the carrier doubles, and `M₄(ℂ)` is where order-one lives but **not** where `J` does.
  ⚠ **2026-12-15:** this holds only for the physical pair `(piWeak, piColour)`. For the derived pair
  `(π, piOp π)` the single `M₄(ℂ)` does carry a real structure, `J = conjTransposeJ`, for every `π`
  (`jRealStructure_conjTransposeJ`, `JCoherence.lean`): that is fork (a).

(b) has a prior already in the tree: `finrank_real_HFGen = 64` and `finrank_complex_HFThree = 96`
are both proved, and both exceed `M₄(ℂ)`'s 32 real dimensions. The carrier was fixed at `M₄(ℂ)`
because `IsOrderOne` is defined there — a real reason, but a different one from "this is where the
spectral triple lives."

`[G]` **Nothing already proved is lost.** `bimod_order_zero` is unconditional (`mul_assoc`, free for
every pair of embeddings), so order-zero for `(piWeak, piColour)` never depended on `J`. Only the
`J`-flavoured restatements are affected, and they were already conditional on an uninhabited
hypothesis. -/

/-- **No real structure on the physical pair.** For *every* `J` and `J_inv` — no invertibility, no
antilinearity, no conjugation-like form assumed.

`b = (0,0,m)` lies in `ker piWeak` but `star b` does not lie in `ker piColour`, so the defining
equation reads `0 = (a nonzero right multiplication)`. -/
theorem not_JRealStructure_piWeak_piColour (J J_inv : HFBlock →ₗ[ℝ] HFBlock) :
    ¬ JRealStructure piWeak piColour J J_inv := by
  intro h
  have hb := h (0, 0, !![1, 0, 0; 0, 0, 0; 0, 0, 0])
  rw [bimodL, piWeak_colour_blind] at hb
  -- the left side collapses: `L 0 = 0`, and `J ∘ 0 ∘ J_inv = 0`
  have hzero : bimodR piColour (star ((0, 0, !![1, 0, 0; 0, 0, 0; 0, 0, 0]) : AFinite)) = 0 := by
    rw [← hb]
    refine LinearMap.ext fun x => ?_
    show J (L (R := ℝ) (0 : HFBlock) (J_inv x)) = 0
    simp [L]
  -- but evaluating it at `1` returns `piColour (star b)`, whose `(1,1)` entry is `1`
  have h1 : piColour (star ((0, 0, !![1, 0, 0; 0, 0, 0; 0, 0, 0]) : AFinite))
      = (0 : HFBlock) := by
    have hx := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f (1 : HFBlock)) hzero
    simpa [bimodR, R_op] using hx
  have h11 := congrFun (congrFun h1 1) 1
  simp [piColour, colourMat, Prod.star_def] at h11

end Compatibility.NCG
