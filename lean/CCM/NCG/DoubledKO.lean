import CCM.NCG.OffDiagonalDirac

/-! # The doubled real structure, inhabited with a non-vacuous Dirac operator

Three results already in the tree, put together:

* `RealStructure.lean` states `IsKORealStructure` on the **single** block and finds the KO data has
  two signs there, not three: `Jγ_FJ⁻¹ = R_op γ` carries no sign (finding 1).
* `Doubling.lean` inhabits `JRealStructureGen` on the doubled carrier with `swapJ (x, y) = (yᴴ, xᴴ)`.
* `OffDiagonalDirac.lean` lands the first non-vacuous Dirac witness, `mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0`.

This file states the KO relations on the **doubled** carrier and inhabits them with `swapJ` and that
witness: `J² = 1`, `JD = DJ`, and `JΓJ = −Γ°`.

**Measured before it was stated** (`FiniteDim_Model_Construction` §2b, 2026-10-02). On the 48-dim
admissible space, `JD = +DJ` holds on an 18-dim subspace and `JD = −DJ` on a 6-dim one. So
`J`-compatibility is a real constraint, and the witness lies in the first subspace. `JΓJ⁻¹ = −Γ°`: on the
doubled carrier the grading relation **does** carry a sign, still in the conjugation slot.

`[G]` **§2–§4's sign is not the Connes `ε″`.** That sign compares `JΓ` with `ΓJ` for the *same* `Γ`.
There the conjugate lands in the right-action grading `Γ°`, as `RealStructure` finding 1 says it must.
**§5 is the same-grading version.** For the mixed grading `Γm = (γ_F, R_op(−χ))`, the witness carries
`(ε, ε′, ε″) = (+1, +1, −1)` against `Γm` itself (`isKOSigns_swapJ_majoranaLH_gammaMix`). That is the
KO-6 sign *pattern*, and only that: do not read KO-dimension 6 off this file (CORE_MANDATES #8).

`[VW]` Both signs are **forced**, not free: §4 proves `ε′ = −1` fails for this `D`, and that the
grading relation fails with the opposite sign.

`[G]` **RE-SCOPED 2026-10-03.** Every result here is **inhabited by a non-SM witness**. The witness
(renamed `majoranaLH_offDiag`, formerly `yukawaOffDiag`) is the forbidden `ν_L ↔ ν̄_L` term
(`FiniteDim_Model_Construction` §2e). The theorems stay true. The genuine Connes–Chamseddine–Marcolli
re-inhabitation, with the electron Yukawa plus the `ν_R` Majorana term, is `NCG/CCMDirac.lean`.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The objects -/

/-- The Frobenius pairing on the doubled carrier: the sum over the two legs. -/
noncomputable def frobPairGen (p q : HFGen) : ℂ := frobPair p.1 q.1 + frobPair p.2 q.2

/-- The **right-action** grading, with the same sign pattern as `gammaGen = prodEnd γ_F (−γ_F)`. -/
noncomputable def gammaOppGen : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (R_op (R := ℝ) chiralityMatrix) (-(R_op (R := ℝ) chiralityMatrix))

/-- **KO real structure on the doubled carrier.** Mirrors `IsKORealStructure` field for field. The
`γ`-relation keeps the conjugation-slot form of `RealStructure` finding 1, with `J⁻¹ = εJ`
substituted. The sign in it is part of the statement, not a parameter (see §4). -/
structure IsKORealStructureGen (ε ε' : ℝ) (J D : HFGen →ₗ[ℝ] HFGen) : Prop where
  /-- `J` is antiunitary for the summed Frobenius pairing. -/
  antiunitary : ∀ p q : HFGen, frobPairGen (J p) (J q) = star (frobPairGen p q)
  sign_eps : IsSign ε
  sign_eps' : IsSign ε'
  /-- `J² = ε`. -/
  J_sq : J * J = ε • 1
  /-- `JD = ε′DJ`. -/
  J_D : J * D = ε' • (D * J)
  /-- `J Γ J⁻¹ = −Γ°`, with `J⁻¹ = εJ` substituted. -/
  J_gamma_conj : J * gammaGen * J = -(ε • gammaOppGen)

/-! ## §2  `swapJ`: the three `J`-only relations -/

theorem e00_conjTranspose : e00ᴴ = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, Matrix.conjTranspose_apply]

theorem swapJ_mul_swapJ : swapJ * swapJ = (1 : ℝ) • (1 : HFGen →ₗ[ℝ] HFGen) := by
  refine LinearMap.ext fun p => ?_
  simp

theorem swapJ_antiunitary (p q : HFGen) :
    frobPairGen (swapJ p) (swapJ q) = star (frobPairGen p q) := by
  have h1 := conjTransposeJ_antiunitary p.1 q.1
  have h2 := conjTransposeJ_antiunitary p.2 q.2
  simp only [conjTransposeJ_apply] at h1 h2
  simp only [frobPairGen, swapJ_apply, h1, h2, star_add]
  exact add_comm _ _

/-- ★ **The grading relation on the doubled carrier carries a sign.**
`J Γ J (x, y) = ((−γ xᴴ)ᴴ, (γ yᴴ)ᴴ) = (−x γ, y γ)`, the last step by `chiralityMatrix_isHermitian`. -/
theorem swapJ_gammaGen_conj :
    swapJ * gammaGen * swapJ = -((1 : ℝ) • gammaOppGen) := by
  have hχ : chiralityMatrixᴴ = chiralityMatrix := chiralityMatrix_isHermitian
  -- Entry-wise: the two `Neg`s on the second leg come through different instances.
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> ext i j <;>
    simp [gammaGen, gammaOppGen, gammaF, prodEnd_apply, L, R_op, Matrix.conjTranspose_mul, hχ]

/-! ## §3  The witness: `swapJ` with the off-diagonal Dirac operator -/

/-- `JD = DJ` for `D = mk4 0 Y Y 0`, `Y x = e₀₀ x e₀₀`: conjugate transpose fixes `e₀₀`. -/
theorem swapJ_majoranaLH_commute :
    swapJ * mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0
      = (1 : ℝ) • (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0 * swapJ) := by
  refine LinearMap.ext fun p => ?_
  simp [mk4_apply, majoranaLH_offDiag_apply, Matrix.conjTranspose_mul, e00_conjTranspose, mul_assoc]

/-- ★ **THE POSITIVE RESULT.** The doubled KO structure `(ε, ε′) = (+1, +1)` is inhabited by
`swapJ` and the off-diagonal Dirac witness. -/
theorem isKORealStructureGen_swapJ_majoranaLH :
    IsKORealStructureGen 1 1 swapJ (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  J_sq := swapJ_mul_swapJ
  J_D := swapJ_majoranaLH_commute
  J_gamma_conj := swapJ_gammaGen_conj

/-- The witness in one statement: twisted order-one, odd for `diag(γ, −γ)`, non-degenerate, not a
left multiplication (`offDiagonalDirac_all`), and **now carrying a KO real structure**.

`[G]` `JRealStructureGen π (piOp π) swapJ swapJ` (`Doubling.lean`) uses the derived pair
`(π, piOp π)`, while order-one here uses `(piWeak, piColour)`. They are different pairs, and this
theorem does not fuse them. -/
theorem offDiagonalDirac_KO :
    IsOrderOneOpp piWeak piColour (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0)
    ∧ IsOddGen (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0)
    ∧ majoranaLH_offDiag * majoranaLH_offDiag ≠ 0
    ∧ IsKORealStructureGen 1 1 swapJ (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) :=
  ⟨offDiagonalDirac_all.1, offDiagonalDirac_all.2.1, offDiagonalDirac_all.2.2.1,
    isKORealStructureGen_swapJ_majoranaLH⟩

/-! ## §4  Vacuity witnesses: both signs are forced -/

/-- `[VW]` **`ε′` is forced.** The same `D` is *not* `J`-anti-compatible. At `(e₀₀, 0)`:
`J D = (e₀₀, 0)` but `−D J = (−e₀₀, 0)`. -/
theorem not_isKORealStructureGen_neg_eps' :
    ¬ IsKORealStructureGen 1 (-1) swapJ (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (e00, 0)).1 0 0) h.J_D
  -- Reduce with the `e₀₀` lemmas first; unfolding `e00` early buries them.
  simp [mk4_apply, majoranaLH_offDiag_apply, e00_mul_e00, e00_conjTranspose] at h1
  norm_num [e00] at h1

/-- `[VW]` **The grading sign is forced.** `J Γ J ≠ +Γ°`. At `(1, 0)`: `JΓJ` gives `−γ`, `Γ°` gives `γ`. -/
theorem swapJ_gammaGen_conj_ne_pos :
    swapJ * gammaGen * swapJ ≠ (1 : ℝ) • gammaOppGen := by
  intro h
  rw [swapJ_gammaGen_conj] at h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).1 0 0) h
  simp [gammaOppGen, prodEnd_apply, R_op, chiralityMatrix] at h1
  norm_num at h1

/-! ## §5  The bridge: all three signs against ONE grading

§2's `JΓJ = −Γ°` lands in the *transported* grading `Γ°`, while `D` is odd against `gammaGen`. So
§3 alone does not put the three KO signs against a single grading. That is what KO bookkeeping needs,
and it was the open review item (`FiniteDim_Model_Construction` §2c).

The **mixed grading** `Γm = prodEnd γ_F (−R_op χ)` (left on the first summand, right on the second)
closes it. `J` maps `Γm` to `−Γm` *itself*, and the witness is odd for it. So the witness carries
`(ε, ε′, ε″) = (+1, +1, −1)` against one grading.

`[G]` That is the KO-dimension-6 sign **pattern**, and only the pattern. `RealStructure`'s guard against
importing KO-dimension 6 by analogy still applies: the carrier is `M₄(ℂ) × M₄(ℂ)` with `AFinite`
embedded, not the Connes–Chamseddine `H_F`.

`[G]` **Measured, not proved here:** the generic `D` in the shipped `gammaGen`-admissible space is NOT
odd for `Γm`; only this witness is. The `Γm`-admissible space is 76-dim and `J`-invariant (§2c).
Whether the model should switch gradings is open item A2 (grading enumeration), and this file does
not decide it. -/

/-- The **mixed grading**: `γ_F` (left) on the first summand, right multiplication by `−χ` on the
second. Written `R_op (−χ)` rather than `−R_op χ`, so only matrix negation appears in proofs. -/
noncomputable def gammaMixGen : HFGen →ₗ[ℝ] HFGen :=
  prodEnd gammaF (R_op (R := ℝ) (-chiralityMatrix))

/-- Oddness against an arbitrary grading `G`. `IsOddGen D` is the case `G = gammaGen`. -/
def IsOddFor (G D : HFGen →ₗ[ℝ] HFGen) : Prop := G * D + D * G = 0

theorem isOddFor_gammaGen_iff (D : HFGen →ₗ[ℝ] HFGen) : IsOddFor gammaGen D ↔ IsOddGen D :=
  Iff.rfl

theorem chiralityMatrix_mul_e00 : chiralityMatrix * e00 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem e00_mul_chiralityMatrix : e00 * chiralityMatrix = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Right-associated forms, for `simp` after `mul_assoc` normalisation. -/
theorem chiralityMatrix_mul_e00_mul (X : HFBlock) : chiralityMatrix * (e00 * X) = e00 * X := by
  rw [← mul_assoc, chiralityMatrix_mul_e00]

theorem e00_mul_chiralityMatrix_mul (X : HFBlock) : e00 * (chiralityMatrix * X) = e00 * X := by
  rw [← mul_assoc, e00_mul_chiralityMatrix]

/-- `Γm` is a grading: `Γm² = 1`. -/
theorem gammaMixGen_mul_self : gammaMixGen * gammaMixGen = 1 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · show chiralityMatrix * (chiralityMatrix * p.1) = p.1
    rw [← mul_assoc, chiralityMatrix_mul_self, one_mul]
  · show p.2 * -chiralityMatrix * -chiralityMatrix = p.2
    rw [mul_assoc, neg_mul_neg, chiralityMatrix_mul_self, mul_one]

/-- ★ **`ε″ = −1` against the grading itself:** `J Γm = −Γm J`.
`J Γm (x, y) = ((−yχ)ᴴ, (χx)ᴴ) = (−χ yᴴ, xᴴ χ)` and `Γm J (x, y) = (χ yᴴ, −xᴴ χ)`. -/
theorem swapJ_gammaMixGen : swapJ * gammaMixGen = (-1 : ℝ) • (gammaMixGen * swapJ) := by
  have hχ : chiralityMatrixᴴ = chiralityMatrix := chiralityMatrix_isHermitian
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> ext i j <;>
    simp [gammaMixGen, gammaF, prodEnd_apply, L, R_op, Matrix.conjTranspose_mul, hχ]

/-- ★ **The witness is odd for `Γm`.** Both `χ e₀₀ = e₀₀` and `e₀₀ χ = e₀₀`, so the left and right
gradings act identically on the `(0,0)` slot that `Y x = e₀₀ x e₀₀` funnels through. -/
theorem isOddFor_gammaMixGen_majoranaLH :
    IsOddFor gammaMixGen (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) := by
  unfold IsOddFor
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [gammaMixGen, gammaF, prodEnd_apply, L, R_op, mk4_apply, majoranaLH_offDiag_apply, mul_assoc,
      chiralityMatrix_mul_e00_mul, e00_mul_chiralityMatrix_mul, e00_mul_chiralityMatrix,
      chiralityMatrix_mul_e00]

/-- **KO sign data against a single grading `G`**: all three signs relative to the grading `D` is
odd against. Compare `IsKORealStructureGen`, whose `γ`-relation lands in a different grading. -/
structure IsKOSigns (ε ε' ε'' : ℝ) (J D G : HFGen →ₗ[ℝ] HFGen) : Prop where
  antiunitary : ∀ p q : HFGen, frobPairGen (J p) (J q) = star (frobPairGen p q)
  sign_eps : IsSign ε
  sign_eps' : IsSign ε'
  sign_eps'' : IsSign ε''
  /-- `G` is a grading. -/
  G_sq : G * G = 1
  /-- `J² = ε`. -/
  J_sq : J * J = ε • 1
  /-- `JD = ε′DJ`. -/
  J_D : J * D = ε' • (D * J)
  /-- `JG = ε″GJ`, against the **same** `G` that `D` is odd for. -/
  J_G : J * G = ε'' • (G * J)
  /-- `D` is odd for `G`. -/
  D_odd : IsOddFor G D

/-- ★★ **THE BRIDGE.** The witness carries `(ε, ε′, ε″) = (+1, +1, −1)` against the single grading
`Γm`. This is the KO-6 sign pattern (see the `[G]` above). -/
theorem isKOSigns_swapJ_majoranaLH_gammaMix :
    IsKOSigns 1 1 (-1) swapJ (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) gammaMixGen where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  sign_eps'' := Or.inr rfl
  G_sq := gammaMixGen_mul_self
  J_sq := swapJ_mul_swapJ
  J_D := swapJ_majoranaLH_commute
  J_G := swapJ_gammaMixGen
  D_odd := isOddFor_gammaMixGen_majoranaLH

/-- `[VW]` **`ε″` is forced:** `J Γm = +Γm J` fails. At `(1, 0)`: `J Γm` gives `(0, χ)`,
`Γm J` gives `(0, −χ)`. -/
theorem not_isKOSigns_pos_eps'' (ε ε' : ℝ) :
    ¬ IsKOSigns ε ε' 1 swapJ (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) gammaMixGen := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).2 0 0) h.J_G
  simp [gammaMixGen, gammaF, prodEnd_apply, L, R_op, chiralityMatrix] at h1
  all_goals norm_num at h1

/-- `[VW]` **`Γm`-oddness is a different condition from `Γ`-oddness.** `mk4 0 1 1 0` is odd for
`gammaGen` but not for `Γm`. At `(0, e₀₂)`: `χ e₀₂ = e₀₂` while `e₀₂ χ = −e₀₂`. -/
theorem isOddGen_one_not_isOddFor_gammaMix :
    IsOddGen (mk4 0 1 1 0) ∧ ¬ IsOddFor gammaMixGen (mk4 0 1 1 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [isOddGen_offDiag_iff]
    exact ⟨by simp [ringCommutator], by simp [ringCommutator]⟩
  · let e02 : HFBlock := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
    have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, e02)).1 0 2) h
    simp [gammaMixGen, gammaF, prodEnd_apply, L, R_op, mk4_apply, e02, chiralityMatrix] at h1

/-! ## §6  Evenness: `Γm` commutes with the CC-doubled algebra, `gammaGen` does not

A spectral-triple grading must commute with the algebra's action. The admissible Dirac operators are
order-one for the **CC double** (`IsOrderOneOpp`: `bimodLOpp`, `bimodROpp`), so that is the action
the grading must commute with. Measured first (`FiniteDim_Model_Construction` §2d, A2 enumeration):
`gammaGen` is even only for the *diagonal* double (`bimodLGen`/`bimodRGen`) and fails on 8 of 20
colour generators of the CC double, whereas `Γm` passes all of them. This section proves both halves.

Mechanism. Under the CC double, colour acts by **left** multiplication on the second summand.
`gammaGen` also puts `χ` on the left there (`−L χ`), and `χ` does not commute with colour matrices
that mix a `χ = +1` row with a `χ = −1` row. `Γm` puts `χ` on the **right** of the second summand,
and right multiplications commute with left ones. -/

/-- Componentwise commutation of `prodEnd`s. -/
theorem commute_prodEnd {f g f' g' : HFBlock →ₗ[ℝ] HFBlock}
    (h₁ : Commute f f') (h₂ : Commute g g') : Commute (prodEnd f g) (prodEnd f' g') :=
  LinearMap.ext fun p => Prod.ext (LinearMap.congr_fun h₁ p.1) (LinearMap.congr_fun h₂ p.2)

/-- ★ **`Γm` is even for the weak (left) action of the CC double.** -/
theorem commute_gammaMixGen_bimodLOpp (a : AFinite) :
    Commute gammaMixGen (bimodLOpp piWeak a) := by
  refine commute_prodEnd (commute_gammaF_bimodL_piWeak a) (LinearMap.ext fun x => ?_)
  show x * piWeak a * -chiralityMatrix = x * -chiralityMatrix * piWeak a
  have key : piWeak a * chiralityMatrix = chiralityMatrix * piWeak a := by
    rw [piWeak_apply]; exact (chirality_commute_weakMat _ _).symm
  -- Right-associate, push `−` out with the matrix lemmas, then commute under it (no `neg_inj`:
  -- the two sides' negations come through different instances).
  rw [mul_assoc, mul_assoc, Matrix.mul_neg, Matrix.neg_mul, key]

/-- ★ **`Γm` is even for the colour (right) action of the CC double.** -/
theorem commute_gammaMixGen_bimodROpp (b : AFinite) :
    Commute gammaMixGen (bimodROpp piColour b) := by
  refine commute_prodEnd (commute_gammaF_bimodR piColour b) (LinearMap.ext fun x => ?_)
  show piColour b * x * -chiralityMatrix = piColour b * (x * -chiralityMatrix)
  rw [mul_assoc]

/-- The colour element that separates the two gradings: `colourMat 0 E₀₁` mixes row 1 (`χ = +1`)
with row 2 (`χ = −1`). -/
noncomputable def colourSep : AFinite := (0, 0, !![0, 1, 0; 0, 0, 0; 0, 0, 0])

/-- `[VW]` ★ **`gammaGen` is NOT even for the CC double.** At `(0, 1)`, entry `(1, 2)`: one order
gives `−χ c = −1`, the other `−c χ = +1`. -/
theorem not_commute_gammaGen_bimodROpp :
    ¬ Commute gammaGen (bimodROpp piColour colourSep) := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, 1)).2 1 2) h
  simp [gammaGen, bimodROpp, prodEnd_apply, gammaF, L, colourSep, colourMat, chiralityMatrix] at h1
  all_goals norm_num at h1

/-- The A2 result in one statement: on the CC double, `Γm` is even and `gammaGen` is not. -/
theorem gammaMix_even_gammaGen_not :
    (∀ a, Commute gammaMixGen (bimodLOpp piWeak a))
    ∧ (∀ b, Commute gammaMixGen (bimodROpp piColour b))
    ∧ ¬ Commute gammaGen (bimodROpp piColour colourSep) :=
  ⟨commute_gammaMixGen_bimodLOpp, commute_gammaMixGen_bimodROpp, not_commute_gammaGen_bimodROpp⟩


/-! ## Deprecated names (renamed 2026-10-03)

The witness is the forbidden `ν_L ↔ ν̄_L` term, not a Yukawa (`FiniteDim_Model_Construction` §2e). The old names stay as aliases so nothing downstream breaks. -/

@[deprecated isKORealStructureGen_swapJ_majoranaLH (since := "2026-10-03")] alias isKORealStructureGen_swapJ_yukawa := isKORealStructureGen_swapJ_majoranaLH
@[deprecated isKOSigns_swapJ_majoranaLH_gammaMix (since := "2026-10-03")] alias isKOSigns_swapJ_yukawa_gammaMix := isKOSigns_swapJ_majoranaLH_gammaMix
@[deprecated isOddFor_gammaMixGen_majoranaLH (since := "2026-10-03")] alias isOddFor_gammaMixGen_yukawa := isOddFor_gammaMixGen_majoranaLH
@[deprecated swapJ_majoranaLH_commute (since := "2026-10-03")] alias swapJ_yukawa_commute := swapJ_majoranaLH_commute

end Compatibility.NCG
