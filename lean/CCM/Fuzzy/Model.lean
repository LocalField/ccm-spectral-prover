import CCM.Fuzzy.Base
import CCM.NCG.Classification.Main

/-!
# The fuzzy `(0,4) × F` model is an even real spectral datum of KO-dimension 2 (link 5)

`fData`: the finite factor of any CCM Dirac operator, as a `32 × 32` complex datum: `D_F = fmat D`
(`fmat D v u = dc D u v`), `G_F = diag(grade)`, `J_F = U_F · conj` with `U_F` the permutation of `Jx`; KO-6
signs `(1, 1, −1)`. Its axioms come from the uniform entry lemmas of `Classification/Structure.lean`.

`fuzzyData`: `baseData × fData`, i.e. exactly `model/spectral/fuzzy.py`'s
`D = Σ_μ γ^μ ⊗ ad(L_μ) ⊗ 1 + γ_B ⊗ 1 ⊗ D_F`, `γ = γ_B ⊗ 1 ⊗ Γm`, `J = (C_B ⊗ T ⊗ U_F) · conj`, with KO-2 signs
`(ε, ε′, ε″) = (−1, 1, −1)`, for **every** `N`, every anti-Hermitian `L_μ` and every `θ ∈ ℝ¹⁰`
(`fuzzyModel`).
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-- The complex matrix of an operator on `HFGen` in the unit basis: row = output unit, column = input. -/
noncomputable def fmat (D : HFGen →ₗ[ℝ] HFGen) : Matrix (Fin 32) (Fin 32) ℂ := fun v u => dc D u v

/-- The grading `Γm` as a diagonal matrix. -/
noncomputable def GF : Matrix (Fin 32) (Fin 32) ℂ := diagonal fun k => (grade k : ℂ)

/-- The unitary part of `J_F`: `(J_F x)_k = conj (x_{Jx k})`. -/
noncomputable def UF : Matrix (Fin 32) (Fin 32) ℂ := fun k l => if l = Jx k then 1 else 0

theorem grade_sq (k : Fin 32) : (grade k : ℂ) * grade k = 1 := by
  have : grade k = 1 ∨ grade k = -1 := by unfold grade; split_ifs <;> simp
  rcases this with h | h <;> simp [h]

theorem grade_Jx (k : Fin 32) : grade (Jx k) = -grade k := by revert k; decide

theorem conjM_GF : conjM GF = GF := by ext i j; by_cases h : i = j <;> simp [GF, h]
theorem conjM_UF : conjM UF = UF := by
  ext k l; simp only [UF, conjM, Matrix.map_apply]; split_ifs <;> simp

theorem UF_mul_self : UF * UF = 1 := by
  ext k l
  simp only [UF, Matrix.mul_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Matrix.one_apply, Jx_Jx]
  by_cases h : k = l <;> simp [h, eq_comm]

theorem UF_conjTranspose : UFᴴ = UF := by
  ext k l; simp only [conjTranspose_apply, UF]
  by_cases h : l = Jx k
  · subst h; simp [Jx_Jx]
  · have h' : ¬ k = Jx l := fun e => h (by rw [e, Jx_Jx])
    simp [h, h']

/-- `J`-intertwining on entries: `swapJ S = T swapJ` gives `T_{Jx v, Jx u} = conj S_{v u}`. -/
theorem dc_J_gen {S T : HFGen →ₗ[ℝ] HFGen} (hJ : swapJ * S = T * swapJ) (u v : Fin 32) :
    dc T (Jx u) (Jx v) = star (dc S u v) := by
  have e := congrArg (fun X : HFGen →ₗ[ℝ] HFGen => ccoef (Jx v) (X (cu u))) hJ
  simp only [Module.End.mul_apply, ccoef_swapJ, Jx_Jx, swapJ_cu, ccoef_D_cu] at e
  exact e.symm

/-- The same in matrix form: `U_F · conj(S) = T · U_F`. -/
theorem UF_conj_fmat {S T : HFGen →ₗ[ℝ] HFGen} (hJ : swapJ * S = T * swapJ) :
    UF * conjM (fmat S) = fmat T * UF := by
  ext k u
  simp only [UF, Matrix.mul_apply, conjM, Matrix.map_apply, fmat, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single (Jx u) (fun w _ hw => if_neg (fun e => hw (by rw [e, Jx_Jx]))) (by simp),
    if_pos (Jx_Jx u).symm]
  have := dc_J_gen hJ u (Jx k)
  rw [Jx_Jx] at this
  exact this.symm

/-- ★ **The finite factor of any CCM operator is an even real datum of KO-dimension 6.** -/
noncomputable def fData (D : HFGen →ₗ[ℝ] HFGen) (h : IsCCMDirac D) : RealEvenData (Fin 32) where
  D := fmat D
  G := GF
  U := UF
  ε := 1
  ε' := 1
  ε'' := -1
  D_herm := by
    ext v u; simp only [conjTranspose_apply, fmat]
    rw [dc_sa h.selfAdjoint h.cLinear u v, star_star]
  G_herm := by rw [GF, diagonal_conjTranspose]; congr 1; ext k; simp
  G_sq := by
    rw [GF, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext k; exact grade_sq k
  odd := by
    ext v u
    simp only [GF, diagonal_mul, mul_diagonal, Matrix.add_apply, fmat, Matrix.zero_apply]
    by_cases hg : grade u = grade v
    · rw [dc_eq_zero_of_grade h.odd u v hg]; ring
    · have : (grade v : ℂ) + grade u = 0 := by
        have hu : grade u = 1 ∨ grade u = -1 := by unfold grade; split_ifs <;> simp
        have hv : grade v = 1 ∨ grade v = -1 := by unfold grade; split_ifs <;> simp
        rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all
      linear_combination (dc D u v) * this
  J_D := by rw [one_smul]; exact UF_conj_fmat h.realStructure
  J_G := by
    rw [conjM_GF]
    ext k l
    simp only [GF, UF, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h; rw [grade_Jx]; push_cast; ring
    · simp
  J_sq := by rw [conjM_UF, one_smul, UF_mul_self]
  U_unit := by rw [UF_conjTranspose, UF_mul_self]

theorem GF_conjTranspose : GFᴴ = GF := (fData 0 IsCCMDirac.zero).G_herm
theorem GF_mul_self : GF * GF = 1 := (fData 0 IsCCMDirac.zero).G_sq
theorem UF_conj_GF : UF * conjM GF = -(GF * UF) := by
  have h : UF * conjM GF = (-1 : ℂ) • (GF * UF) := (fData 0 IsCCMDirac.zero).J_G
  rw [neg_one_smul] at h; exact h

section
variable {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D)
include h
theorem fmat_conjTranspose : (fmat D)ᴴ = fmat D := (fData D h).D_herm
theorem GF_fmat_anticomm : GF * fmat D + fmat D * GF = 0 := (fData D h).odd
theorem UF_conj_fmatD : UF * conjM (fmat D) = fmat D * UF := UF_conj_fmat h.realStructure
end

/-- ★★ **The fuzzy `(0,4) × F` model**, for every `N`, every anti-Hermitian `L_μ` and every CCM `D_F`:
an even real datum of KO-dimension 2. -/
noncomputable def fuzzyData (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (D : HFGen →ₗ[ℝ] HFGen) (h : IsCCMDirac D) : RealEvenData ((Fin 4 × (Fin N × Fin N)) × Fin 32) :=
  (baseData N L hL).prod (fData D h) (by simp [baseData, fData])

theorem fuzzyData_D (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (D : HFGen →ₗ[ℝ] HFGen) (h : IsCCMDirac D) :
    (fuzzyData N L hL D h).D =
      (∑ μ, gam μ ⊗ₖ adL (L μ)) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ) +
        (gamB ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) ⊗ₖ fmat D := rfl

theorem fuzzyData_signs (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (D : HFGen →ₗ[ℝ] HFGen) (h : IsCCMDirac D) :
    (fuzzyData N L hL D h).ε = -1 ∧ (fuzzyData N L hL D h).ε' = 1 ∧ (fuzzyData N L hL D h).ε'' = -1 := by
  simp [fuzzyData, RealEvenData.prod, baseData, fData]

/-- ★★★ **Every point of the trainable fuzzy `(0,4) × F` model** — any `N`, any anti-Hermitian `L_μ`, any
`θ ∈ ℝ¹⁰` — is an even real spectral datum of KO-dimension 2. -/
noncomputable def fuzzyModel (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (θ : Fin 10 → ℝ) : RealEvenData ((Fin 4 × (Fin N × Fin N)) × Fin 32) :=
  fuzzyData N L hL (modelOp θ) (isCCMDirac_modelOp θ)

end CCM.Fuzzy
