import CCM.NCG.Grading
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # RealStructure — the KO signs on the single block, where there are only **two**

The real-structure relations are `J² = ε`, `JD = ε′DJ`, and the
`γ`-relation. This file states them on the single block `M₄(ℂ)` and derives their consequences. They take
`(J, D, γ_F)` and no algebra; the relation between `J` and the algebra is `SpinorBimodule.JRealStructure`.

**1. The `γ`-relation belongs in the *conjugation* slot, and there it has no sign (§5).**
`conjTransposeJ_no_gamma_sign` proves that the natural antilinear
involution satisfies `Jγ_F = ε″γ_FJ` for **no** real `ε″`. `γ_F` is a **left**
multiplication and conjugation by `J` turns a left action into a **right** one,
so `Jγ_FJ⁻¹` is a *right* multiplication and can never be `±` a left
one unless `γ` is central, which `diag(1,1,−1,−1)` is not. The relation that holds is

    J ∘ₗ γ_F ∘ₗ J⁻¹  =  R_op γ

and for `conjTransposeJ` it holds exactly: `Jγ J⁻¹ x = (g xᴴ)ᴴ = x gᴴ = x g`, by
`chiralityMatrix_isHermitian` (`Grading` §6).

**2. So `ε″` is not a parameter on this carrier.** `ε` and
`ε′` remain — both sides of `J² = ε` and `JD = ε′DJ` live in the *same* slot — but `ε″` does
not. `IsKORealStructure` below therefore takes **two** signs, not three.

All three KO signs `(ε, ε′, ε″) = (1, 1, −1)` appear on the doubled carrier, against the grading `Γm`
(`DoubledKO.lean` §5, `CCMDirac.lean`).
-/

namespace Compatibility.NCG

open Matrix
open scoped ComplexOrder

/-! ## §1  Signs -/

/-- A sign: `+1` or `−1`. -/
def IsSign (ε : ℝ) : Prop := ε = 1 ∨ ε = -1

theorem IsSign.mul_self {ε : ℝ} (h : IsSign ε) : ε * ε = 1 := by
  rcases h with rfl | rfl <;> norm_num

/-! ## §2  The pairing `⟪a,b⟫ = tr(aᴴb)` -/

/-- The Frobenius pairing. -/
noncomputable def frobPair (a b : HFBlock) : ℂ := (aᴴ * b).trace

/-- Nondegeneracy, from `Matrix.trace_conjTranspose_mul_self_eq_zero_iff`. -/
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
already supplies (§4). -/

/-- **A real structure with KO signs `ε`, `ε′`.** -/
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

/-- **`J` is antilinear — derived.** It follows from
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

/-- Antiunitary, by trace cyclicity: `⟪Ja,Jb⟫ = tr(a bᴴ)` and `star ⟪a,b⟫ = tr(bᴴa)`. -/
theorem conjTransposeJ_antiunitary (a b : HFBlock) :
    frobPair (conjTransposeJ a) (conjTransposeJ b) = star (frobPair a b) := by
  simp only [frobPair, conjTransposeJ_apply, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.trace_mul_comm _ _

/-- **The `γ`-relation in the conjugation slot, with no sign.**
`Jγ J⁻¹ x = (g xᴴ)ᴴ = x gᴴ = x g`, the last step being `chiralityMatrix_isHermitian`. -/
theorem conjTransposeJ_gamma_conj :
    conjTransposeJ * gammaF * conjTransposeJ = (1 : ℝ) • R_op (R := ℝ) chiralityMatrix := by
  refine LinearMap.ext fun x => ?_
  show (chiralityMatrix * xᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, chiralityMatrix_isHermitian]
  simp [R_op, LinearMap.mulRight_apply]

/-- The **commutation** form fails for every sign. The conjugation form
holds (`conjTransposeJ_gamma_conj`). -/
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

/-! ## §6  Self-adjointness

Stated as a **pairing identity** rather than via an `Inner` instance and `LinearMap.adjoint`. -/

/-- Self-adjointness against the Frobenius pairing. -/
def IsSelfAdjointWrtFrob (T : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : HFBlock, frobPair (T a) b = frobPair a (T b)

/-- Left multiplication by a Hermitian matrix is self-adjoint. (The corresponding condition on `J`, which is
*anti*linear, has a different shape: antiunitarity, `frobPair (J a) (J b) = star (frobPair a b)`, the
`antiunitary` field of `IsKORealStructure`.) -/
theorem isSelfAdjointWrtFrob_L {X : HFBlock} (hX : _root_.Matrix.IsHermitian X) :
    IsSelfAdjointWrtFrob (L (R := ℝ) X) := by
  intro a b
  show ((X * a)ᴴ * b).trace = (aᴴ * (X * b)).trace
  rw [Matrix.conjTranspose_mul, hX, Matrix.mul_assoc]

/-- Right multiplication too — which is where self-adjointness differs from oddness (see §6a). -/
theorem isSelfAdjointWrtFrob_R_op {Y : HFBlock} (hY : _root_.Matrix.IsHermitian Y) :
    IsSelfAdjointWrtFrob (R_op (R := ℝ) Y) := by
  intro a b
  show ((a * Y)ᴴ * b).trace = (aᴴ * (b * Y)).trace
  rw [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc]

/-- **`γ_F` is self-adjoint as an operator.** -/
theorem isSelfAdjointWrtFrob_gammaF : IsSelfAdjointWrtFrob gammaF :=
  isSelfAdjointWrtFrob_L chiralityMatrix_isHermitian

/-- The nondegenerate Yukawa witness is self-adjoint as an operator. -/
theorem isSelfAdjointWrtFrob_yukawaSym :
    IsSelfAdjointWrtFrob (L (R := ℝ) yukawaBlockSym) :=
  isSelfAdjointWrtFrob_L yukawaBlockSym_isHermitian

/-! ### §6a  Oddness and self-adjointness constrain **different** legs

`Grading` §7 proves that oddness of a two-sided `D : x ↦ d₁ x d₂` constrains the **left leg only**.
Self-adjointness, via the two lemmas above, holds when **both** `d₁` and `d₂` are Hermitian. -/

/-! ## §7  A bundled Dirac candidate -/

/-- Three conditions, bundled: odd with respect to the grading, self-adjoint, and with
**nondegenerate square** (so `H = D²` does not collapse to the tracial case). The
`J`-relation is `IsKORealStructure`, kept separate because it takes `J`. -/
structure IsDiracCandidate (D : HFBlock →ₗ[ℝ] HFBlock) : Prop where
  odd : IsOddWrtGammaF D
  selfAdjoint : IsSelfAdjointWrtFrob D
  sq_ne_zero : D * D ≠ 0

/-- **Inhabited.** `yukawaBlockSym = E₀₂ + E₂₀` satisfies all three at once. Note it is exactly the
*nondegenerate* witness of `Grading` §4a that does this — `yukawaBlock = E₀₂` would fail the third. -/
theorem isDiracCandidate_yukawaSym : IsDiracCandidate (L (R := ℝ) yukawaBlockSym) where
  odd := isOddWrtGammaF_yukawaSym
  selfAdjoint := isSelfAdjointWrtFrob_yukawaSym
  sq_ne_zero := by
    intro hc
    have h1 := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f (1 : HFBlock)) hc
    simp only [Module.End.mul_apply, L, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      Matrix.mul_one] at h1
    exact yukawaBlockSym_sq_ne_zero h1

/-! ## §8  `JRealStructure piWeak piColour` has no solution, for **every** `J`

`piWeak` kills the `M₃(ℂ)` summand
(`piWeak_colour_blind`) while `piColour` does not, so at `b = (0,0,m)` the left side of the condition is
`J ∘ 0 ∘ J_inv = 0` and the right side is a nonzero right multiplication. This needs **no hypothesis on `J` or
`J_inv`**, not even that they are inverse.

`JCoherence.lean` has a second proof, by dimension: `J_inv` is necessarily the inverse of `J`, conjugation by `J` is a
bijection of `End_ℝ(HFBlock)`, and so a real structure forces

    finrank ℝ (range π)  =  finrank ℝ (range π')

while `range piWeak` has real dimension 6 and `range piColour` has 20 (`RangeDimension.lean`).

`JRealStructure` itself can be satisfied: for every `π` by the pair `(π, piOp π)` with
`J = J_inv = conjTransposeJ` (`jRealStructure_conjTransposeJ`, `JCoherence.lean`).

The negative result reflects the particle/antiparticle doubling of Connes' finite geometry: `J` exchanges two
*isomorphic* halves, and `H_F` is built as `A ⊕ A°`. A single `M₄(ℂ)` with weak on rows and colour on columns has no two
isomorphic halves to exchange. The doubled carrier is in `Doubling.lean`. Order-zero for `(piWeak, piColour)` does not
depend on `J` (`bimod_order_zero`). -/

/-- **No real structure on `(piWeak, piColour)`.** For *every* `J` and `J_inv` — no invertibility, no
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
