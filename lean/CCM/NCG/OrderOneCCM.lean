/-
# `diracCCM` satisfies CCM's order-one condition, for all `a, b`

Owed since `CCMDirac.lean` (2026-10-03): "`IsOrderOneCCM diracCCM` for all `a, b` (checked numerically, not
proved here)". Proved here, through the split `D = S + T` (`diracCCM_eq_add`).

* `T` (the `ν_R` Majorana block) commutes with `π(a)` outright (`commute_majoranaT_bimodLCCM`, G2a), so it
  contributes nothing to `[D, π(a)]`.
* `S` (the electron Yukawa) acts as `X ↦ (e₁₃ + e₃₁) X e₀₀` on particles and `Y ↦ e₀₀ Y (e₃₁ + e₁₃)` on
  antiparticles. The only fact needed is that the lepton slot `e₀₀` commutes with every colour matrix
  (`e00_mul_colourMat`). On particles, `π°(b)` is right multiplication by a colour matrix, which then passes
  through the trailing `e₀₀`. On antiparticles, `π(a)` is left multiplication by a colour matrix, which passes
  through the leading `e₀₀`, so `[S, π(a)]` is already zero there.

`[VW]` The condition is not vacuous on this carrier: `not_isOrderOneCCM_majoranaLH` (`CCMDirac.lean`) exhibits
an operator that fails it.
-/
import CCM.NCG.MajoranaInvisible

namespace Compatibility.NCG

/-- The lepton slot commutes with every colour matrix. -/
theorem e00_mul_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    e00 * colourMat l m = colourMat l m * e00 := by
  rw [e00, colourMat]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem e00_mul_colourMat_mul (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (x : HFBlock) :
    e00 * (colourMat l m * x) = colourMat l m * (e00 * x) := by
  rw [← mul_assoc, e00_mul_colourMat, mul_assoc]

/-- **The Yukawa block is order one** for CCM's pairing. -/
theorem isOrderOneCCM_yukawaS : IsOrderOneCCM yukawaS := by
  intro a b
  refine LinearMap.ext fun p => ?_
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, yukawaS, mk4_apply, bimodLCCM,
    bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, piWeak_apply,
    piColour_apply, yukawaE, yukawaEBar, LinearMap.add_apply, LinearMap.mulLeftRight_apply,
    LinearMap.zero_apply, add_zero, zero_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_zero, mul_add, add_mul, sub_mul,
      mul_assoc, e00_mul_colourMat]
    abel
  · simp only [Prod.snd_sub, Prod.snd_zero, mul_add, add_mul, sub_mul,
      mul_assoc, e00_mul_colourMat_mul]
    abel

/-- ★ **`IsOrderOneCCM diracCCM`**: `[[D, π(a)], π°(b)] = 0` for all `a, b ∈ A_F`. -/
theorem isOrderOneCCM_diracCCM : IsOrderOneCCM diracCCM := by
  intro a b
  have hT := commute_majoranaT_bimodLCCM a
  have h : ringCommutator diracCCM (bimodLCCM a) = ringCommutator yukawaS (bimodLCCM a) := by
    rw [ringCommutator, sub_eq_zero] at hT
    rw [diracCCM_eq_add, ringCommutator, ringCommutator, add_mul, mul_add, hT]
    abel
  rw [h]
  exact isOrderOneCCM_yukawaS a b

end Compatibility.NCG
