import CCM.Fuzzy.Fluct

/-!
# The product's order one is exactly the finite factor's (link 5, `§11 P1` vacuity witness)

`product_orderOne_iff`: for any `ℂ`-linear `D_F` and `N ≥ 1`, the Clifford-form vacuum
`Σ γ^μ ⊗ ad(L_μ) ⊗ 1 + γ_B ⊗ 1 ⊗ D_F` satisfies order one for all of `M_N(ℂ) ⊗ A_F` **iff** `D_F` satisfies CCM's
order one (`IsOrderOneCCM`). The backward direction is `vac_orderOne`. The forward direction takes
`m = n = 1`, where the base drops out and only `γ_B ⊗ 1 ⊗ [[D_F, π_F(a)], π°_F(b)]` is left.

`product_orderOne_fails_majoranaLH`: with the non-SM `ν_L ↔ ν̄_L` operator in place of `D(θ)` (`fuzzy.py`'s P1
witness), the product fails order one. So the product condition is exactly as selective as the finite one.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-- Order one of the finite factor in matrix form, from `ℂ`-linearity and order one alone. -/
theorem fmat_orderOne' {D : HFGen →ₗ[ℝ] HFGen} (hC : IsCLinearGen D) (hO : IsOrderOneCCM D) (a b : AFinite) :
    (fmat D * piF a - piF a * fmat D) * piFo b = piFo b * (fmat D * piF a - piF a * fmat D) := by
  have hD : ∀ (c : ℂ) (x : HFGen), D (c • x) = c • D x := hC.map_csmul
  have hP := bimodLCCM_csmul a
  have hQ := bimodRCCM_csmul b
  have hX : ∀ (c : ℂ) (x : HFGen), (D * bimodLCCM a - bimodLCCM a * D) (c • x) =
      c • (D * bimodLCCM a - bimodLCCM a * D) x := by
    intro c x; simp only [LinearMap.sub_apply, Module.End.mul_apply, hP, hD, smul_sub]
  have e := congrArg fmat (hO a b)
  simp only [ringCommutator] at e
  rw [fmat_sub, fmat_mul hX, fmat_mul hQ, fmat_sub, fmat_mul hD, fmat_mul hP, fmat_zero] at e
  exact sub_eq_zero.mp e

/-- Matrix-level order one gives operator-level order one. -/
theorem isOrderOneCCM_of_fmat {D : HFGen →ₗ[ℝ] HFGen} (hC : IsCLinearGen D)
    (h : ∀ a b, (fmat D * piF a - piF a * fmat D) * piFo b = piFo b * (fmat D * piF a - piF a * fmat D)) :
    IsOrderOneCCM D := by
  intro a b
  have hD : ∀ (c : ℂ) (x : HFGen), D (c • x) = c • D x := hC.map_csmul
  have hP := bimodLCCM_csmul a
  have hQ := bimodRCCM_csmul b
  have hX : ∀ (c : ℂ) (x : HFGen), (D * bimodLCCM a - bimodLCCM a * D) (c • x) =
      c • (D * bimodLCCM a - bimodLCCM a * D) x := by
    intro c x; simp only [LinearMap.sub_apply, Module.End.mul_apply, hP, hD, smul_sub]
  have hT : IsCLinearGen (ringCommutator (ringCommutator D (bimodLCCM a)) (bimodRCCM b)) := by
    intro p
    simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, hP, hQ, hD, map_sub, smul_sub]
  have e : fmat (ringCommutator (ringCommutator D (bimodLCCM a)) (bimodRCCM b)) = 0 := by
    simp only [ringCommutator]
    rw [fmat_sub, fmat_mul hX, fmat_mul hQ, fmat_sub, fmat_mul hD, fmat_mul hP]
    exact sub_eq_zero.mpr (h a b)
  exact eq_zero_of_dc hT fun u v => congrFun (congrFun e v) u

/-- ★★ **The product satisfies order one iff the finite factor does.** -/
theorem product_orderOne_iff (L : Fin 4 → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) {D : HFGen →ₗ[ℝ] HFGen}
    (hC : IsCLinearGen D) :
    (∀ m n a b, Commute (cliffD (vacNab L) (vacPhi (N + 1) D) * piC m a - piC m a * cliffD (vacNab L) (vacPhi (N + 1) D))
      (piCo n b)) ↔ IsOrderOneCCM D := by
  constructor
  · intro h
    refine isOrderOneCCM_of_fmat hC fun a b => ?_
    have e := (h 1 1 a b).eq
    have hn : ∀ μ, vacNab L μ * pM 1 a - pM 1 a * vacNab L μ = 0 := fun μ => by
      rw [vacNab_comm, Matrix.mul_one, Matrix.one_mul, sub_self, zero_kronecker, zero_kronecker]
    rw [piC, cliffD_comm, vacPhi_comm] at e
    simp only [hn, kronecker_zero, Finset.sum_const_zero, zero_add, piCo, pMo, transpose_one] at e
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at e
    ext k l
    have e' := congrFun (congrFun e (0, ((0, 0), k))) (0, ((0, 0), l))
    simp only [kroneckerMap_apply, Matrix.one_apply_eq, one_mul] at e'
    have g : gamB 0 0 = -1 := by simp [gamB]
    rw [g] at e'
    simpa using e'
  · intro hO m n a b
    refine cliffD_orderOne (fun μ => vacNab_orderOne L μ m n a b) ?_
    show Commute (vacPhi (N + 1) D * pM m a - pM m a * vacPhi (N + 1) D) (pMo n b)
    have e : vacPhi (N + 1) D * pM m a - pM m a * vacPhi (N + 1) D =
        (m ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) ⊗ₖ (fmat D * piF a - piF a * fmat D) := vacPhi_comm D m a
    rw [e]
    show _ * pMo n b = pMo n b * _
    simp only [pMo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [fmat_orderOne' hC hO a b]

theorem isCLinearGen_majoranaLH : IsCLinearGen (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) := by
  intro p
  refine Prod.ext ?_ ?_ <;> simp [Matrix.mul_smul, Matrix.smul_mul]

/-- ★ **Vacuity witness (`fuzzy.py` P1).** With the forbidden `ν_L ↔ ν̄_L` operator in place of `D(θ)`, the product
fails order one, for every `N ≥ 1` and every `L_μ`. -/
theorem product_orderOne_fails_majoranaLH (L : Fin 4 → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ¬ ∀ m n a b, Commute (cliffD (vacNab L) (vacPhi (N + 1) (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0)) * piC m a -
        piC m a * cliffD (vacNab L) (vacPhi (N + 1) (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0))) (piCo n b) :=
  fun h => not_isOrderOneCCM_majoranaLH ((product_orderOne_iff L isCLinearGen_majoranaLH).mp h)

end CCM.Fuzzy
