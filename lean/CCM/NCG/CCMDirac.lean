import CCM.NCG.SuperselectionLH

/-! # A genuine CCM Dirac operator: re-inhabiting the KO results

**Measured first** (`Formalization/computations/ncg_ccm_dirac_space.py`; `FiniteDim_Model_Construction`
§2e). Under the full Connes–Chamseddine–Marcolli condition set (`D = D*`, ℂ-linear, odd for `Γm`,
`JD = DJ`, `[D, ℂ_F] = 0`, and order-one for CCM's own pairing `π = (L w, L c)`,
`π° = Jπ J⁻¹ = (R c, R w)`), the admissible space is **exactly `D(Y) ≅ ℝ¹⁰`**:
`Y = (Y_ν, Y_e, Y_u, Y_d, Y_R)`, with the quark Yukawas colour-diagonal and colour-universal. The old
witness `majoranaLH_offDiag` (`ν_L ↔ ν̄_L`) is not in it.

This file takes the member `Y_e = Y_R = 1`: the electron Yukawa (`e_L ↔ e_R`, particle block, with its
`J`-image on antiparticles) plus the `ν_R` Majorana term (`ν_R ↔ ν̄_R`, off-diagonal). It
re-inhabits `IsKORealStructureGen` and `IsKOSigns` with it, re-checks the vacuity results on it, and
proves the left-handed lepton sector is **not** central for it, so the Yukawa breaks the
superselection. It also states CCM's order-one pairing and proves the old witness fails it.

Labels: rows `↑L, ↓L, ↑R, ↓R`; columns `lepton, colour 1–3`. Copy 2 is the `swapJ`-transpose.

`[G]` `IsOrderOneCCM diracCCM` for all `a, b` is proved in `OrderOneCCM.lean` (2026-10-15). Still owed:
the statement that the admissible space is all of `D(Y)` (a measurement: the space is not
characterised in Lean).
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Matrix units and the operator -/

noncomputable def e02 : HFBlock := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
noncomputable def e20 : HFBlock := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]
noncomputable def e13 : HFBlock := !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
noncomputable def e31 : HFBlock := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0]
noncomputable def e10 : HFBlock := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Electron Yukawa on particles: `e_R ↦ e_L` and `e_L ↦ e_R` (`x ↦ e₁₃ x e₀₀ + e₃₁ x e₀₀`). -/
noncomputable def yukawaE : HFBlock →ₗ[ℝ] HFBlock :=
  LinearMap.mulLeftRight ℝ (e13, e00) + LinearMap.mulLeftRight ℝ (e31, e00)

/-- Its `J`-image on antiparticles: `x ↦ e₀₀ x e₃₁ + e₀₀ x e₁₃`. -/
noncomputable def yukawaEBar : HFBlock →ₗ[ℝ] HFBlock :=
  LinearMap.mulLeftRight ℝ (e00, e31) + LinearMap.mulLeftRight ℝ (e00, e13)

/-- `ν_R` Majorana, antiparticle → particle: `ν̄_R ↦ ν_R` (`x ↦ e₂₀ x e₂₀`). -/
noncomputable def majoranaR : HFBlock →ₗ[ℝ] HFBlock := LinearMap.mulLeftRight ℝ (e20, e20)

/-- Its adjoint, particle → antiparticle (`x ↦ e₀₂ x e₀₂`). -/
noncomputable def majoranaRAdj : HFBlock →ₗ[ℝ] HFBlock := LinearMap.mulLeftRight ℝ (e02, e02)

/-- **`D(Y)` at `Y_e = Y_R = 1`**: `[[S, T*], [T, S̄]]` with `S` the electron Yukawa and `T` the
`ν_R` Majorana term. Numerically it satisfies every CCM condition (`ncg_ccm_dirac_space.py`). -/
noncomputable def diracCCM : HFGen →ₗ[ℝ] HFGen := mk4 yukawaE majoranaR majoranaRAdj yukawaEBar

/-! ### Evaluation lemmas (definitional) and matrix-unit arithmetic -/

theorem diracCCM_apply (p : HFGen) : diracCCM p =
    (e13 * p.1 * e00 + e31 * p.1 * e00 + e20 * p.2 * e20,
     e02 * p.1 * e02 + (e00 * p.2 * e31 + e00 * p.2 * e13)) := rfl

theorem gammaMixGen_apply (p : HFGen) :
    gammaMixGen p = (chiralityMatrix * p.1, p.2 * -chiralityMatrix) := rfl

theorem lhLeptonSector_apply (p : HFGen) :
    lhLeptonSector p = (pLH * (p.1 * pLep), pLep * p.2 * pLH) := rfl

theorem e13_conjTranspose : e13ᴴ = e31 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e13, e31, Matrix.conjTranspose_apply]
theorem e31_conjTranspose : e31ᴴ = e13 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e13, e31, Matrix.conjTranspose_apply]
theorem e20_conjTranspose : e20ᴴ = e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, e02, Matrix.conjTranspose_apply]
theorem e02_conjTranspose : e02ᴴ = e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, e02, Matrix.conjTranspose_apply]

-- χ = diag(1, 1, −1, −1): left multiplication reads the row index, right the column index.
theorem chi_e13 : chiralityMatrix * e13 = e13 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e13, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
theorem chi_e31 : chiralityMatrix * e31 = -e31 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e31, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
theorem chi_e20 : chiralityMatrix * e20 = -e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
theorem e13_chi : e13 * chiralityMatrix = -e13 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e13, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
theorem e31_chi : e31 * chiralityMatrix = e31 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e31, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
theorem e02_chi : e02 * chiralityMatrix = -e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem chi_e13_mul (X : HFBlock) : chiralityMatrix * (e13 * X) = e13 * X := by rw [← mul_assoc, chi_e13]
theorem chi_e31_mul (X : HFBlock) : chiralityMatrix * (e31 * X) = -(e31 * X) := by
  rw [← mul_assoc, chi_e31, neg_mul]
theorem chi_e20_mul (X : HFBlock) : chiralityMatrix * (e20 * X) = -(e20 * X) := by
  rw [← mul_assoc, chi_e20, neg_mul]
theorem e13_chi_mul (X : HFBlock) : e13 * (chiralityMatrix * X) = -(e13 * X) := by
  rw [← mul_assoc, e13_chi, neg_mul]
theorem e31_chi_mul (X : HFBlock) : e31 * (chiralityMatrix * X) = e31 * X := by rw [← mul_assoc, e31_chi]
theorem e02_chi_mul (X : HFBlock) : e02 * (chiralityMatrix * X) = -(e02 * X) := by
  rw [← mul_assoc, e02_chi, neg_mul]

/-! ## §2  The KO structure, re-inhabited -/

/-- `JD = DJ` for the CCM operator: `swapJ` exchanges `S ↔ S̄` and `T ↔ T*`. -/
theorem swapJ_diracCCM_commute : swapJ * diracCCM = (1 : ℝ) • (diracCCM * swapJ) := by
  rw [one_smul]
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [Module.End.mul_apply, diracCCM_apply, swapJ_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, e00_conjTranspose,
      e13_conjTranspose, e31_conjTranspose, e20_conjTranspose, e02_conjTranspose, mul_assoc] <;> abel

/-- The CCM operator is odd for the mixed grading `Γm`. -/
theorem isOddFor_gammaMixGen_diracCCM : IsOddFor gammaMixGen diracCCM := by
  unfold IsOddFor
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, gammaMixGen_apply, diracCCM_apply, mul_add, add_mul,
      mul_assoc, Matrix.mul_neg, Matrix.neg_mul, chi_e13_mul, chi_e31_mul, chi_e20_mul,
      e13_chi_mul, e31_chi_mul, e02_chi_mul, chi_e13, chi_e31, chi_e20, e13_chi, e31_chi, e02_chi] <;>
    abel

/-- ★ **`IsKORealStructureGen` re-inhabited by a genuine CCM `D_F`.** -/
theorem isKORealStructureGen_swapJ_diracCCM : IsKORealStructureGen 1 1 swapJ diracCCM where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  J_sq := swapJ_mul_swapJ
  J_D := swapJ_diracCCM_commute
  J_gamma_conj := swapJ_gammaGen_conj

/-- ★★ **`IsKOSigns` re-inhabited by a genuine CCM `D_F`:** `(ε, ε′, ε″) = (+1, +1, −1)` against the
single grading `Γm`, which the CCM operator is odd for. This is the KO-6 sign pattern. -/
theorem isKOSigns_swapJ_diracCCM_gammaMix :
    IsKOSigns 1 1 (-1) swapJ diracCCM gammaMixGen where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  sign_eps'' := Or.inr rfl
  G_sq := gammaMixGen_mul_self
  J_sq := swapJ_mul_swapJ
  J_D := swapJ_diracCCM_commute
  J_G := swapJ_gammaMixGen
  D_odd := isOddFor_gammaMixGen_diracCCM

/-! ## §3  Vacuity, re-checked on the genuine operator -/

/-- `[VW]` **`ε′ = +1` is forced on the CCM operator.** At `(e₁₀, 0)` (an `e_L`): `J D` and `D J`
both give `(0, e₀₃)`, so `JD = −DJ` would force `1 = −1` at entry `(0, 3)`. -/
theorem not_isKOSigns_diracCCM_neg_eps' (ε ε'' : ℝ) (G : HFGen →ₗ[ℝ] HFGen) :
    ¬ IsKOSigns ε (-1) ε'' swapJ diracCCM G := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (e10, 0)).2 0 3) h.J_D
  simp only [Module.End.mul_apply, LinearMap.smul_apply, diracCCM_apply, swapJ_apply, Prod.smul_snd,
    Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_four] at h1
  simp [e00, e02, e20, e13, e31, e10] at h1
  all_goals norm_num at h1

/-- `[VW]` **`ε″ = −1` is forced for every `D`.** The `J_G` field does not involve `D`. -/
theorem not_isKOSigns_pos_eps''_any (ε ε' : ℝ) (D : HFGen →ₗ[ℝ] HFGen) :
    ¬ IsKOSigns ε ε' 1 swapJ D gammaMixGen := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).2 0 0) h.J_G
  simp [gammaMixGen, gammaF, prodEnd_apply, L, R_op, chiralityMatrix] at h1
  all_goals norm_num at h1

/-- ★ **The Yukawa breaks the left-handed lepton sector.** `lhLeptonSector` does not commute with the
CCM operator. At `(e₁₀, 0)`: `P` fixes `e_L`, `D` sends it to `e_R` (outside the sector), and `P`
kills `e_R`. So `D P ≠ P D` at entry `(3, 0)`. Compare `lhLeptonSector_central` for the non-SM witness. -/
theorem not_commute_lhLeptonSector_diracCCM : ¬ Commute lhLeptonSector diracCCM := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (e10, 0)).1 3 0) h.eq
  simp only [Module.End.mul_apply, diracCCM_apply, lhLeptonSector_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_four] at h1
  simp [pLH, pLep, e00, e20, e13, e31, e10] at h1

/-! ## §4  CCM's order-one pairing, and the old witness fails it -/

/-- CCM's left action on `HFGen`: weak on particles, lepton/colour on antiparticles. -/
noncomputable def bimodLCCM (a : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) (piWeak a)) (L (R := ℝ) (piColour a))

/-- CCM's right action `π°(b) = J π(b*) J⁻¹`: colour on particles, weak on antiparticles. -/
noncomputable def bimodRCCM (b : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (R_op (R := ℝ) (piColour b)) (R_op (R := ℝ) (piWeak b))

/-- **Order-one for CCM's pairing.** The tree's `IsOrderOneOpp` instead pairs `(L w, R w)` with
`(R c, L c)`. The two agree on copy 1 and differ in the cross-copy pairing, which is exactly what the
off-diagonal block feels (§2e). -/
def IsOrderOneCCM (D : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∀ a b, ringCommutator (ringCommutator D (bimodLCCM a)) (bimodRCCM b) = 0

/-- `[VW]` ★ **The old witness fails CCM's order-one.** At `a = b = (1, 0, 0)` and `p = (0, e₀₀)`, the
double commutator returns `−e₀₀` in the first summand. So `IsOrderOneOpp` (which the old witness
satisfies, `offDiagonalDirac_all`) and `IsOrderOneCCM` are different conditions, and the forbidden
`ν_L ↔ ν̄_L` term passes only the former. -/
theorem not_isOrderOneCCM_majoranaLH : ¬ IsOrderOneCCM (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, e00)).1 0 0) (h (1, 0, 0) (1, 0, 0))
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, bimodLCCM, bimodRCCM,
    prodEnd_apply, mk4_apply, LinearMap.zero_apply, zero_add, add_zero, majoranaLH_offDiag_apply,
    L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, piWeak_apply, piColour_apply,
    Prod.fst_sub, Prod.fst_zero, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply,
    Fin.sum_univ_four] at h1
  simp [weakMat, colourMat, e00] at h1

end Compatibility.NCG
