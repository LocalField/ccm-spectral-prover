import CCM.NCG.Classification.KernelCert
import CCM.NCG.ModelBasis

/-!
# The CCM classification: the condition set is exactly the trainable family (link 3)

`isCCMDirac_iff`: a real-linear operator on `HFGen` satisfies the CCM condition set (self-adjoint,
`ℂ`-linear, odd for `Γm`, `JD = DJ`, `[D, π(ℂ_F)] = 0`, order-one) **if and only if** it is `diracY Y` for
some `Y = (Y_ν, Y_e, Y_u, Y_d, Y_R) ∈ ℂ⁵`; `diracY_injective` makes that parametrisation one-to-one, so the
condition set is a copy of `ℂ⁵ ≅ ℝ¹⁰`. `isCCMDirac_iff_modelOp` states the same in the model's own
coordinates: the condition set is exactly the set of operators the model can train to.

The proof is uniqueness: `ccm_kernel` (generated) shows a CCM operator whose five representative couplings
vanish is zero, and `D − diracY (couplings of D)` is such an operator.
-/

namespace Compatibility.NCG

open Matrix

theorem dc_sub (D D' : HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) : dc (D - D') u v = dc D u v - dc D' u v := by
  unfold dc; rw [LinearMap.sub_apply, ccoef_sub]

theorem dc_add (D D' : HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) : dc (D + D') u v = dc D u v + dc D' u v := by
  unfold dc; rw [LinearMap.add_apply, ccoef_add]

theorem dc_rsmul (r : ℝ) (D : HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) : dc (r • D) u v = r * dc D u v := by
  unfold dc; rw [LinearMap.smul_apply, ccoef_rsmul]

theorem dc_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (D : ι → HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) :
    dc (∑ i ∈ s, c i • D i) u v = ∑ i ∈ s, (c i : ℂ) * dc (D i) u v := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold dc; simp [-ccoef_D_cu]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, dc_add, dc_rsmul, ih]

section Reps
variable (Y : Yukawa)
local macro "dcY" : tactic => `(tactic| (unfold dc; simp [-ccoef_D_cu, ccoef, cu, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, Matrix.mul_add, Matrix.add_mul, single_mul_mul_single, Matrix.single_apply]))
theorem dc_diracY_nu : dc (diracY Y) 8 0 = Y.nu := by dcY
theorem dc_diracY_e : dc (diracY Y) 12 4 = Y.e := by dcY
theorem dc_diracY_u : dc (diracY Y) 9 1 = Y.u := by dcY
theorem dc_diracY_d : dc (diracY Y) 13 5 = Y.d := by dcY
theorem dc_diracY_R : dc (diracY Y) 18 8 = Y.R := by dcY
end Reps

theorem IsCCMDirac.sub {D D' : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (h' : IsCCMDirac D') :
    IsCCMDirac (D - D') := by
  convert h.add (h'.smul (-1)) using 1
  exact LinearMap.ext fun p => by simp [sub_eq_add_neg]

/-- Two CCM operators with the same five representative couplings are equal. -/
theorem IsCCMDirac.eq_of_reps {D D' : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (h' : IsCCMDirac D')
    (h1 : dc D 8 0 = dc D' 8 0) (h2 : dc D 12 4 = dc D' 12 4) (h3 : dc D 9 1 = dc D' 9 1)
    (h4 : dc D 13 5 = dc D' 13 5) (h5 : dc D 18 8 = dc D' 18 8) : D = D' :=
  sub_eq_zero.mp <| ccm_kernel _ (h.sub h') (by rw [dc_sub, h1, sub_self]) (by rw [dc_sub, h2, sub_self])
    (by rw [dc_sub, h3, sub_self]) (by rw [dc_sub, h4, sub_self]) (by rw [dc_sub, h5, sub_self])

/-- ★★★ **Classification.** The CCM condition set is exactly the family `diracY`. -/
theorem isCCMDirac_iff (D : HFGen →ₗ[ℝ] HFGen) : IsCCMDirac D ↔ ∃ Y : Yukawa, D = diracY Y := by
  constructor
  · intro h
    refine ⟨⟨dc D 8 0, dc D 12 4, dc D 9 1, dc D 13 5, dc D 18 8⟩, ?_⟩
    exact h.eq_of_reps (isCCMDirac_diracY _) (by rw [dc_diracY_nu]) (by rw [dc_diracY_e])
      (by rw [dc_diracY_u]) (by rw [dc_diracY_d]) (by rw [dc_diracY_R])
  · rintro ⟨Y, rfl⟩
    exact isCCMDirac_diracY Y

/-- The parametrisation is one-to-one, so the condition set is a copy of `ℂ⁵ ≅ ℝ¹⁰`. -/
theorem diracY_injective : Function.Injective diracY := by
  intro Y Y' h
  have e1 := congrArg (fun D => dc D 8 0) h; have e2 := congrArg (fun D => dc D 12 4) h
  have e3 := congrArg (fun D => dc D 9 1) h; have e4 := congrArg (fun D => dc D 13 5) h
  have e5 := congrArg (fun D => dc D 18 8) h
  simp only [dc_diracY_nu, dc_diracY_e, dc_diracY_u, dc_diracY_d, dc_diracY_R] at e1 e2 e3 e4 e5
  cases Y; cases Y'; simp_all

/-- The model's coordinates of a coupling: the inverse of `yukawaOfTheta`. -/
noncomputable def thetaOfYukawa (Y : Yukawa) : Fin 10 → ℝ :=
  ![-Y.nu.im, Y.nu.re, -Y.u.im, Y.u.re, -Y.e.im, Y.e.re, -Y.d.im, Y.d.re, Y.R.im, Y.R.re]

theorem yukawaOfTheta_thetaOfYukawa (Y : Yukawa) : yukawaOfTheta (thetaOfYukawa Y) = Y := by
  cases Y; simp [yukawaOfTheta, thetaOfYukawa, Complex.ext_iff]

/-- The model's operator is the family at the model's coordinates. -/
theorem modelOp_eq_diracY (θ : Fin 10 → ℝ) : modelOp θ = diracY (yukawaOfTheta θ) := by
  have hM := isCCMDirac_modelOp θ
  have hD := isCCMDirac_diracY (yukawaOfTheta θ)
  have key : ∀ u v : Fin 32, dc (modelOp θ) u v = ∑ j, (θ j : ℂ) * dc (diracY (yukawaOfTheta (Pi.single j 1))) u v :=
    fun u v => by rw [modelOp, dc_sum]; simp only [modelTriples_eq]
  refine hM.eq_of_reps hD ?_ ?_ ?_ ?_ ?_ <;>
    simp only [key, dc_diracY_nu, dc_diracY_e, dc_diracY_u, dc_diracY_d, dc_diracY_R] <;>
    simp [yukawaOfTheta, Fin.sum_univ_succ, Pi.single_apply, Complex.ext_iff]

/-- ★★★ **The condition set is exactly what the model can train to.** -/
theorem isCCMDirac_iff_modelOp (D : HFGen →ₗ[ℝ] HFGen) : IsCCMDirac D ↔ ∃ θ : Fin 10 → ℝ, D = modelOp θ := by
  rw [isCCMDirac_iff]
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨thetaOfYukawa Y, by rw [modelOp_eq_diracY, yukawaOfTheta_thetaOfYukawa]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨yukawaOfTheta θ, modelOp_eq_diracY θ⟩

end Compatibility.NCG
