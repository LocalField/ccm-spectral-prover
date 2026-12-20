import CCM.Fuzzy.Product

/-!
# The fuzzy type-(0,4) base, uniformly in `N` (link 5)

`V = ℂ⁴` carries anti-Hermitian `γ^μ` with `(γ^μ)² = −1` (the matrices of `model/spectral/fuzzy.py`'s
`clifford_04`, copied literally), `γ_B = γ¹γ²γ³γ⁴` and `C_B = γ¹γ³`. On `M_N(ℂ)` (vectorised row-major)
`ad(L) = L ⊗ 1 − 1 ⊗ Lᵀ`, and `X ↦ X*` is `T · conj` with `T` the transposition. `baseData` is the
Barrett–Glaser `(0,4)` geometry `D_B = Σ_μ γ^μ ⊗ ad(L_μ)`, `γ = γ_B ⊗ 1`, `J = (C_B ⊗ T) · conj`, with KO-4
signs `(ε, ε′, ε″) = (−1, 1, 1)`, for **every** `N` and **every** anti-Hermitian `L_μ`.
-/

open Matrix
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  The Clifford module -/

/-- The `(0,4)` generators (`fuzzy.clifford_04`). -/
noncomputable def gam : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, Complex.I, 0; 0, 0, 0, Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
  | 1 => !![0, 0, 1, 0; 0, 0, 0, 1; (-1), 0, 0, 0; 0, (-1), 0, 0]
  | 2 => !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, (-Complex.I); 0, 0, (-Complex.I), 0]
  | 3 => !![0, 1, 0, 0; (-1), 0, 0, 0; 0, 0, 0, (-1); 0, 0, 1, 0]

/-- `γ_B = γ¹γ²γ³γ⁴`. -/
noncomputable def gamB : Matrix (Fin 4) (Fin 4) ℂ := !![(-1), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, (-1)]

/-- `C_B = γ¹γ³`, the unitary part of `J_V`. -/
noncomputable def CB : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, (-1), 0, 0; (-1), 0, 0, 0]

local macro "m4" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [gam, gamB, CB, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]))

theorem gamB_eq_prod : gamB = gam 0 * gam 1 * gam 2 * gam 3 := by m4
theorem CB_eq_prod : CB = gam 0 * gam 2 := by m4
theorem gam_conjTranspose (μ : Fin 4) : (gam μ)ᴴ = -gam μ := by fin_cases μ <;> m4
theorem gam_sq (μ : Fin 4) : gam μ * gam μ = -1 := by fin_cases μ <;> m4
theorem gamB_conjTranspose : gamBᴴ = gamB := by m4
theorem gamB_sq : gamB * gamB = 1 := by m4
theorem gamB_anticomm (μ : Fin 4) : gamB * gam μ + gam μ * gamB = 0 := by fin_cases μ <;> m4
theorem CB_conj_gam (μ : Fin 4) : CB * conjM (gam μ) = gam μ * CB := by fin_cases μ <;> m4
theorem CB_conj_CB : CB * conjM CB = -1 := by m4
theorem CB_conj_gamB : CB * conjM gamB = gamB * CB := by m4
theorem CB_unit : CBᴴ * CB = 1 := by m4

/-! ## §2  `M_N(ℂ)`: `ad(L)` and the transposition -/

variable {N : ℕ}

/-- `ad(L) X = LX − XL` on row-major `vec X`. -/
def adL (L : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) - (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ Lᵀ

/-- `vec(X*) = T · conj(vec X)`. -/
def Tm (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem neg_kron_neg {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) : (-A) ⊗ₖ (-B) = A ⊗ₖ B := by
  ext; simp [kroneckerMap_apply]

theorem kron_neg_left {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext; simp [kroneckerMap_apply]
theorem kron_neg_right {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext; simp [kroneckerMap_apply]
theorem conjM_sub {ι κ : Type*} (A B : Matrix ι κ ℂ) : conjM (A - B) = conjM A - conjM B := by ext; simp

theorem adL_conjTranspose {L : Matrix (Fin N) (Fin N) ℂ} (hL : Lᴴ = -L) : (adL L)ᴴ = -adL L := by
  have hT : (Lᵀ)ᴴ = -Lᵀ := by
    ext i j; simpa [conjTranspose_apply] using congrFun (congrFun hL j) i
  simp only [adL, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one, hL, hT]
  ext; simp [kroneckerMap_apply]; ring

theorem Tm_kron (A B : Matrix (Fin N) (Fin N) ℂ) : Tm N * (A ⊗ₖ B) = (B ⊗ₖ A) * Tm N := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Tm, kroneckerMap_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

theorem conjM_Tm : conjM (Tm N) = Tm N := by ext p q; unfold Tm; split_ifs <;> simp [*]

theorem Tm_mul_self : Tm N * Tm N = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Tm, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, ite_and, Matrix.one_apply,
    Prod.mk.injEq]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', and_comm]
  split_ifs <;> simp_all

theorem Tm_conjTranspose : (Tm N)ᴴ = Tm N := by
  ext p q; simp only [conjTranspose_apply, Tm]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem Tm_conj_adL {L : Matrix (Fin N) (Fin N) ℂ} (hL : Lᴴ = -L) : Tm N * conjM (adL L) = adL L * Tm N := by
  have hc : conjM L = -Lᵀ := by
    ext i j; have := congrFun (congrFun hL j) i; simp [conjTranspose_apply] at this; simp [this]
  have hcT : conjM Lᵀ = -L := by ext i j; simpa using congrFun (congrFun hc j) i
  rw [adL, conjM_sub, conjM_kronecker, conjM_kronecker, conjM_one, hc, hcT, Matrix.mul_sub, Tm_kron, Tm_kron,
    Matrix.sub_mul, kron_neg_left, kron_neg_right, neg_mul, neg_mul, sub_neg_eq_add, neg_add_eq_sub]

theorem conjM_sum {ι κ α : Type*} [Fintype α] (f : α → Matrix ι κ ℂ) : conjM (∑ a, f a) = ∑ a, conjM (f a) := by
  ext; simp [Matrix.sum_apply]

/-! ## §3  The base datum -/

/-- ★ **The fuzzy `(0,4)` geometry is an even real datum of KO-dimension 4**, for every `N` and every
anti-Hermitian `L_μ`. -/
noncomputable def baseData (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) :
    RealEvenData (Fin 4 × (Fin N × Fin N)) where
  D := ∑ μ, gam μ ⊗ₖ adL (L μ)
  G := gamB ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
  U := CB ⊗ₖ Tm N
  ε := -1
  ε' := 1
  ε'' := 1
  D_herm := by
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [conjTranspose_kronecker, gam_conjTranspose, adL_conjTranspose (hL μ), neg_kron_neg]
  G_herm := by rw [conjTranspose_kronecker, gamB_conjTranspose, conjTranspose_one]
  G_sq := by rw [← mul_kronecker_mul, gamB_sq, Matrix.mul_one, one_kronecker_one]
  odd := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← add_kronecker,
      gamB_anticomm, zero_kronecker]
  J_D := by
    rw [one_smul, conjM_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, CB_conj_gam, Tm_conj_adL (hL μ)]
  J_G := by
    rw [one_smul, conjM_kronecker, conjM_one, ← mul_kronecker_mul, ← mul_kronecker_mul, CB_conj_gamB,
      Matrix.mul_one, Matrix.one_mul]
  J_sq := by
    rw [conjM_kronecker, conjM_Tm, ← mul_kronecker_mul, CB_conj_CB, Tm_mul_self, kron_neg_left, one_kronecker_one,
      neg_one_smul]
  U_unit := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, CB_unit, Tm_conjTranspose, Tm_mul_self, one_kronecker_one]

end CCM.Fuzzy
