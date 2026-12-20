import CCM.Fuzzy.Generic
import CCM.Fuzzy.OrderOne

/-!
# The fuzzy `(0,4) × F` model in Clifford form, `V ⊗ (M_N ⊗ H_F)` (link 5)

`model/spectral/fuzzy.py` writes every Dirac operator of the model as `D = Σ_μ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ` with `∇_μ`, `Φ`
operators on the fiber `M_N(ℂ) ⊗ H_F` (`dirac_fluct`). This file is that form.

* `Fiber`: a grading `G` and a real structure `U · conj` on the fiber with `J² = 1`, `JG = −GJ` (KO-6 signs).
* `cliffordData F ∇ Φ`: for anti-Hermitian, even, `J`-real `∇_μ` and Hermitian, odd, `J`-real `Φ`, the
  operator `cliffD ∇ Φ` is an even real datum of KO-dimension 2. Any fields, not only the vacuum.
* `fiberMF N`, `vacData`: the model's fiber (`G = 1 ⊗ Γm`, `U = T ⊗ U_F`) and the vacuum
  `∇_μ = ad(L_μ) ⊗ 1`, `Φ = 1 ⊗ D_F`. `vacData_reindex_*`: up to `Equiv.prodAssoc` this is `fuzzyData`
  (the product of triples, `Model.lean`).
* Order zero, evenness, order one and `J π(x*) J⁻¹ = π°(x)` in this grouping (`vac_*`). `vac_pi_eq_jc` is the
  form `fluct_orderOne` uses.
* `chiral_witness`: for **any** gauge fields `∇_μ` and the vacuum Higgs `Φ = 1 ⊗ D_F`, the chiral form
  `⟨Jξ, Dη⟩` takes the value `Y_ν` on a pair of basis vectors of `H⁺`. So in KO 2 the antisymmetric form
  is not zero on `H⁺` whenever `Y_ν ≠ 0`.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  Fibers and Clifford data -/

/-- A fiber with KO-6-type data: grading `G`, real structure `U · conj`, `J² = 1`, `JG = −GJ`. -/
structure Fiber (κ : Type*) [Fintype κ] [DecidableEq κ] where
  G : Matrix κ κ ℂ
  U : Matrix κ κ ℂ
  G_herm : Gᴴ = G
  G_sq : G * G = 1
  J_G : U * conjM G = -(G * U)
  J_sq : U * conjM U = 1
  U_unit : Uᴴ * U = 1

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `Σ_μ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ` (`fuzzy.dirac_fluct`). -/
noncomputable def cliffD (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) : Matrix (Fin 4 × κ) (Fin 4 × κ) ℂ :=
  ∑ μ, gam μ ⊗ₖ nab μ + gamB ⊗ₖ Φ

/-- Admissible fields: `∇_μ` anti-Hermitian, even, `J`-real; `Φ` Hermitian, odd, `J`-real. -/
structure Fiber.Fields (F : Fiber κ) (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) : Prop where
  nab_anti : ∀ μ, (nab μ)ᴴ = -nab μ
  nab_even : ∀ μ, F.G * nab μ = nab μ * F.G
  nab_J : ∀ μ, F.U * conjM (nab μ) = nab μ * F.U
  Φ_herm : Φᴴ = Φ
  Φ_odd : F.G * Φ + Φ * F.G = 0
  Φ_J : F.U * conjM Φ = Φ * F.U

theorem CB_unit' : CB * CBᴴ = 1 := mul_eq_one_comm.mp CB_unit

/-- ★ **Every admissible field configuration is an even real datum of KO-dimension 2.** -/
noncomputable def cliffordData (F : Fiber κ) (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) (h : F.Fields nab Φ) :
    RealEvenData (Fin 4 × κ) where
  D := cliffD nab Φ
  G := gamB ⊗ₖ F.G
  U := CB ⊗ₖ F.U
  ε := -1
  ε' := 1
  ε'' := -1
  D_herm := by
    rw [cliffD, conjTranspose_add, conjTranspose_sum, conjTranspose_kronecker, gamB_conjTranspose, h.Φ_herm]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [conjTranspose_kronecker, gam_conjTranspose, h.nab_anti, neg_kron_neg]
  G_herm := by rw [conjTranspose_kronecker, gamB_conjTranspose, F.G_herm]
  G_sq := by rw [← mul_kronecker_mul, gamB_sq, F.G_sq, one_kronecker_one]
  odd := by
    have h1 : ∀ μ, (gamB ⊗ₖ F.G) * (gam μ ⊗ₖ nab μ) + (gam μ ⊗ₖ nab μ) * (gamB ⊗ₖ F.G) = 0 := fun μ => by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← h.nab_even μ, ← add_kronecker, gamB_anticomm,
        zero_kronecker]
    have h2 : (gamB ⊗ₖ F.G) * (gamB ⊗ₖ Φ) + (gamB ⊗ₖ Φ) * (gamB ⊗ₖ F.G) = 0 := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, gamB_sq, ← kronecker_add, h.Φ_odd, kronecker_zero]
    rw [cliffD, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
    calc _ = (∑ μ, ((gamB ⊗ₖ F.G) * (gam μ ⊗ₖ nab μ) + (gam μ ⊗ₖ nab μ) * (gamB ⊗ₖ F.G))) +
          ((gamB ⊗ₖ F.G) * (gamB ⊗ₖ Φ) + (gamB ⊗ₖ Φ) * (gamB ⊗ₖ F.G)) := by
          rw [Finset.sum_add_distrib]; abel
      _ = 0 := by rw [Finset.sum_eq_zero fun μ _ => h1 μ, h2, add_zero]
  J_D := by
    rw [one_smul, cliffD, conjM_add, conjM_sum, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, CB_conj_gam, h.nab_J]
    · rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, CB_conj_gamB, h.Φ_J]
  J_G := by
    rw [conjM_kronecker, ← mul_kronecker_mul, CB_conj_gamB, F.J_G, kron_neg_right, ← mul_kronecker_mul,
      neg_one_smul]
  J_sq := by
    rw [conjM_kronecker, ← mul_kronecker_mul, CB_conj_CB, F.J_sq, kron_neg_left, one_kronecker_one, neg_one_smul]
  U_unit := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, CB_unit, F.U_unit, one_kronecker_one]

@[simp] theorem cliffordData_D (F : Fiber κ) (nab Φ) (h : F.Fields nab Φ) : (cliffordData F nab Φ h).D = cliffD nab Φ :=
  rfl

/-- `J (Σ γ^μ ⊗ A_μ + γ_B ⊗ B) J⁻¹ = Σ γ^μ ⊗ J_F A_μ J_F⁻¹ + γ_B ⊗ J_F B J_F⁻¹`. -/
theorem cliffordData_jc (F : Fiber κ) (nab Φ) (h : F.Fields nab Φ) (A : Fin 4 → Matrix κ κ ℂ) (B : Matrix κ κ ℂ) :
    (cliffordData F nab Φ h).jc (cliffD A B) =
      cliffD (fun μ => F.U * conjM (A μ) * F.Uᴴ) (F.U * conjM B * F.Uᴴ) := by
  have hg : ∀ μ, CB * conjM (gam μ) * CBᴴ = gam μ := fun μ => by
    rw [CB_conj_gam, Matrix.mul_assoc, CB_unit', Matrix.mul_one]
  have hB : CB * conjM gamB * CBᴴ = gamB := by rw [CB_conj_gamB, Matrix.mul_assoc, CB_unit', Matrix.mul_one]
  show (CB ⊗ₖ F.U) * conjM (cliffD A B) * (CB ⊗ₖ F.U)ᴴ = _
  rw [cliffD, cliffD, conjM_add, conjM_sum, conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hg]
  · rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hB]

/-! ## §2  Order one in Clifford form -/

theorem cliffD_comm (nab : Fin 4 → Matrix κ κ ℂ) (Φ p : Matrix κ κ ℂ) :
    cliffD nab Φ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ p) - ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ p) * cliffD nab Φ =
      ∑ μ, gam μ ⊗ₖ (nab μ * p - p * nab μ) + gamB ⊗ₖ (Φ * p - p * Φ) := by
  simp only [cliffD, Matrix.add_mul, Matrix.mul_add, Finset.sum_mul, Finset.mul_sum, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, kron_sub_right, Finset.sum_sub_distrib]
  abel

theorem commute_kron_one_kron (A : Matrix (Fin 4) (Fin 4) ℂ) {X q : Matrix κ κ ℂ} (h : Commute X q) :
    Commute (A ⊗ₖ X) ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ q) := by
  show (A ⊗ₖ X) * (1 ⊗ₖ q) = (1 ⊗ₖ q) * (A ⊗ₖ X)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h.eq]

/-- Order one in Clifford form reduces to the fiber: `[[∇_μ, p], q] = 0` and `[[Φ, p], q] = 0`. -/
theorem cliffD_orderOne {nab : Fin 4 → Matrix κ κ ℂ} {Φ p q : Matrix κ κ ℂ}
    (hn : ∀ μ, Commute (nab μ * p - p * nab μ) q) (hΦ : Commute (Φ * p - p * Φ) q) :
    Commute (cliffD nab Φ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ p) - ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ p) * cliffD nab Φ)
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ q) := by
  rw [cliffD_comm]
  exact (Commute.sum_left _ _ _ fun μ _ => commute_kron_one_kron _ (hn μ)).add_left (commute_kron_one_kron _ hΦ)

/-! ## §3  The model's fiber and its vacuum -/

variable {N : ℕ}

/-- The fiber `M_N(ℂ) ⊗ H_F`, with `G = 1 ⊗ Γm` and `J = (T ⊗ U_F) · conj`. -/
noncomputable def fiberMF (N : ℕ) : Fiber ((Fin N × Fin N) × Fin 32) where
  G := (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF
  U := Tm N ⊗ₖ UF
  G_herm := by rw [conjTranspose_kronecker, conjTranspose_one, GF_conjTranspose]
  G_sq := by rw [← mul_kronecker_mul, Matrix.one_mul, GF_mul_self, one_kronecker_one]
  J_G := by
    rw [conjM_kronecker, conjM_one, ← mul_kronecker_mul, UF_conj_GF, Matrix.mul_one, kron_neg_right,
      ← mul_kronecker_mul, Matrix.one_mul]
  J_sq := by
    rw [conjM_kronecker, conjM_Tm, conjM_UF, ← mul_kronecker_mul, Tm_mul_self, UF_mul_self, one_kronecker_one]
  U_unit := by
    rw [conjTranspose_kronecker, Tm_conjTranspose, UF_conjTranspose, ← mul_kronecker_mul, Tm_mul_self,
      UF_mul_self, one_kronecker_one]

/-- The vacuum gauge field `∇_μ = ad(L_μ) ⊗ 1`. -/
def vacNab (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  fun μ => adL (L μ) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ)

/-- The vacuum Higgs `Φ = 1 ⊗ D_F`. -/
noncomputable def vacPhi (N : ℕ) (D : HFGen →ₗ[ℝ] HFGen) : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ fmat D

theorem vacFields (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
    (h : IsCCMDirac D) : (fiberMF N).Fields (vacNab L) (vacPhi N D) where
  nab_anti μ := by rw [vacNab, conjTranspose_kronecker, adL_conjTranspose (hL μ), conjTranspose_one, kron_neg_left]
  nab_even μ := by
    show ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF) * (adL (L μ) ⊗ₖ 1) = (adL (L μ) ⊗ₖ 1) * (1 ⊗ₖ GF)
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  nab_J μ := by
    show (Tm N ⊗ₖ UF) * conjM (adL (L μ) ⊗ₖ 1) = (adL (L μ) ⊗ₖ 1) * (Tm N ⊗ₖ UF)
    rw [conjM_kronecker, conjM_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Tm_conj_adL (hL μ), Matrix.mul_one,
      Matrix.one_mul]
  Φ_herm := by rw [vacPhi, conjTranspose_kronecker, conjTranspose_one, fmat_conjTranspose h]
  Φ_odd := by
    show ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF) * (1 ⊗ₖ fmat D) + (1 ⊗ₖ fmat D) * (1 ⊗ₖ GF) = 0
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, ← kronecker_add, GF_fmat_anticomm h,
      kronecker_zero]
  Φ_J := by
    show (Tm N ⊗ₖ UF) * conjM (1 ⊗ₖ fmat D) = (1 ⊗ₖ fmat D) * (Tm N ⊗ₖ UF)
    rw [conjM_kronecker, conjM_one, ← mul_kronecker_mul, ← mul_kronecker_mul, UF_conj_fmatD h, Matrix.mul_one,
      Matrix.one_mul]

/-- ★ **The vacuum of the fuzzy `(0,4) × F` model in Clifford form**, KO-dimension 2. -/
noncomputable def vacData (N : ℕ) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (D : HFGen →ₗ[ℝ] HFGen) (h : IsCCMDirac D) : RealEvenData (Fin 4 × ((Fin N × Fin N) × Fin 32)) :=
  cliffordData (fiberMF N) (vacNab L) (vacPhi N D) (vacFields L hL h)

section Bridge
variable (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
  (h : IsCCMDirac D)

/-- The Clifford-form vacuum **is** the product of triples `fuzzyData`, regrouped. -/
theorem vacData_reindex_D :
    reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (fuzzyData N L hL D h).D = (vacData N L hL D h).D := by
  rw [fuzzyData_D]
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp [cliffD, vacNab, vacPhi, vacData, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, mul_assoc]

theorem vacData_reindex_G :
    reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (fuzzyData N L hL D h).G = (vacData N L hL D h).G :=
  kronecker_assoc _ _ _

theorem vacData_reindex_U :
    reindex (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (fuzzyData N L hL D h).U = (vacData N L hL D h).U :=
  kronecker_assoc _ _ _

end Bridge

/-! ## §4  The algebra in Clifford form: order zero, evenness, order one, `J` -/

/-- `π(m ⊗ a)` and `π°(n ⊗ b)` on the fiber. -/
noncomputable def pM (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ piF a
noncomputable def pMo (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ nᵀ) ⊗ₖ piFo b

/-- ... and on the whole space. -/
noncomputable def piC (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ pM m a
noncomputable def piCo (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ pMo n b

theorem pM_orderZero (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) : Commute (pM m a) (pMo n b) := by
  show pM m a * pMo n b = pMo n b * pM m a
  simp only [pM, pMo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [fmat_orderZero]

theorem vacNab_orderOne (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) (m n : Matrix (Fin N) (Fin N) ℂ)
    (a b : AFinite) : Commute (vacNab L μ * pM m a - pM m a * vacNab L μ) (pMo n b) := by
  have e : vacNab L μ * pM m a - pM m a * vacNab L μ = ((L μ * m - m * L μ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ piF a := by
    rw [vacNab, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kron_sub_left,
      adL_comm_left]
  rw [e]
  show _ * pMo n b = pMo n b * _
  simp only [pMo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [fmat_orderZero]

theorem vacPhi_orderOne {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    Commute (vacPhi N D * pM m a - pM m a * vacPhi N D) (pMo n b) := by
  have e : vacPhi N D * pM m a - pM m a * vacPhi N D =
      (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (fmat D * piF a - piF a * fmat D) := by
    rw [vacPhi, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kron_sub_right]
  rw [e]
  show _ * pMo n b = pMo n b * _
  simp only [pMo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [fmat_orderOne h a b]

section Vac
variable (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
  (h : IsCCMDirac D)

theorem vac_orderZero (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) : Commute (piC m a) (piCo n b) := by
  show piC m a * piCo n b = piCo n b * piC m a
  rw [piC, piCo, ← mul_kronecker_mul, ← mul_kronecker_mul, (pM_orderZero m n a b).eq]

theorem vac_even (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) : Commute (vacData N L hL D h).G (piC m a) := by
  show (gamB ⊗ₖ ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF)) * piC m a = piC m a * (gamB ⊗ₖ (1 ⊗ₖ GF))
  simp only [piC, pM, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [fmat_even]

/-- ★ **Order one for the vacuum in Clifford form.** -/
theorem vac_orderOne (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    Commute ((vacData N L hL D h).D * piC m a - piC m a * (vacData N L hL D h).D) (piCo n b) :=
  cliffD_orderOne (fun μ => vacNab_orderOne L μ m n a b) (vacPhi_orderOne h m n a b)

/-- `J π(n*, b*) J⁻¹ = π°(n, b)`. -/
theorem vac_J_opposite (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) :
    (vacData N L hL D h).U * conjM (piC nᴴ (star b)) = piCo n b * (vacData N L hL D h).U := by
  have hn : conjM nᴴ = nᵀ := by ext i j; simp [conjTranspose_apply]
  show (CB ⊗ₖ (Tm N ⊗ₖ UF)) * conjM (piC nᴴ (star b)) = piCo n b * (CB ⊗ₖ (Tm N ⊗ₖ UF))
  rw [piC, piCo, pM, pMo, conjM_kronecker, conjM_kronecker, conjM_kronecker, conjM_one, conjM_one, hn]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Tm_kron, fmat_J_opposite]

/-- The form `fluct_orderOne` consumes: `π(m, a) = J π°(m*, a*) J⁻¹`. -/
theorem vac_pi_eq_jc (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) :
    piC m a = (vacData N L hL D h).jc (piCo mᴴ (star a)) := by
  have e := (vacData N L hL D h).jc_eq_of _ _ (vac_J_opposite L hL h mᴴ (star a))
  rw [conjTranspose_conjTranspose, star_star] at e
  rw [← e, RealEvenData.jc_jc]
  show piC m a = ((-1 : ℂ) * star (-1 : ℂ)) • piC m a
  simp

end Vac

/-! ## §5  The chiral form is not zero on `H⁺` -/

theorem CBh_gam_03 (μ : Fin 4) : (CBᴴ * gam μ) 0 3 = 0 := by
  fin_cases μ <;> simp [CB, gam, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]

theorem CBh_gamB_03 : (CBᴴ * gamB) 0 3 = 1 := by
  simp [CB, gamB, Matrix.mul_apply, Fin.sum_univ_four, conjTranspose_apply]

theorem grade_16 : grade 16 = -1 := by decide
theorem grade_8 : grade 8 = -1 := by decide
theorem Jx_16 : Jx 16 = 0 := by decide

/-- The two vectors: `ξ = e₀ ⊗ E₀₀ ⊗ (ν̄ unit 16)`, `η = e₃ ⊗ E₀₀ ⊗ (ν unit 8)`. -/
def chiralP (N : ℕ) : Fin 4 × ((Fin (N + 1) × Fin (N + 1)) × Fin 32) := (0, ((0, 0), 16))
def chiralQ (N : ℕ) : Fin 4 × ((Fin (N + 1) × Fin (N + 1)) × Fin 32) := (3, ((0, 0), 8))

/-- The entry of `U*D` between them is `D_F`'s `ν` coupling, for **any** gauge fields `∇_μ`. -/
theorem UhD_chiral_entry (nab : Fin 4 → Matrix ((Fin (N + 1) × Fin (N + 1)) × Fin 32) ((Fin (N + 1) × Fin (N + 1)) × Fin 32) ℂ)
    (D : HFGen →ₗ[ℝ] HFGen) :
    ((CB ⊗ₖ (fiberMF (N + 1)).U)ᴴ * cliffD nab (vacPhi (N + 1) D)) (chiralP N) (chiralQ N) = dc D 8 0 := by
  have hT : (Tm (N + 1)) (0, 0) (0, 0) = 1 := by simp [Tm]
  have hU : (UF * fmat D) 16 8 = dc D 8 0 := by
    simp only [Matrix.mul_apply, UF, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      fmat, Jx_16]
  show ((CB ⊗ₖ (Tm (N + 1) ⊗ₖ UF))ᴴ * cliffD nab (vacPhi (N + 1) D)) (0, ((0, 0), 16)) (3, ((0, 0), 8)) = _
  rw [conjTranspose_kronecker, conjTranspose_kronecker, Tm_conjTranspose, UF_conjTranspose, cliffD, vacPhi,
    Matrix.mul_add, Finset.mul_sum]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sum_apply, kroneckerMap_apply,
    CBh_gam_03, zero_mul, Finset.sum_const_zero, zero_add, CBh_gamB_03, one_mul, hT, hU]

/-- ★ **The chiral form is nonzero on `H⁺`.** For any admissible gauge fields and the vacuum Higgs `1 ⊗ D_F`, two
basis vectors of `H⁺` pair to `D_F`'s `ν` coupling under `⟨Jξ, Dη⟩`. -/
theorem chiral_witness (nab : Fin 4 → Matrix ((Fin (N + 1) × Fin (N + 1)) × Fin 32) ((Fin (N + 1) × Fin (N + 1)) × Fin 32) ℂ)
    {D : HFGen →ₗ[ℝ] HFGen} (hF : (fiberMF (N + 1)).Fields nab (vacPhi (N + 1) D)) :
    let X := cliffordData (fiberMF (N + 1)) nab (vacPhi (N + 1) D) hF
    X.G *ᵥ Pi.single (chiralP N) 1 = Pi.single (chiralP N) 1 ∧
      X.G *ᵥ Pi.single (chiralQ N) 1 = Pi.single (chiralQ N) 1 ∧
      X.form (Pi.single (chiralP N) 1) (Pi.single (chiralQ N) 1) = dc D 8 0 := by
  intro X
  have hG : ∀ p : Fin 4 × ((Fin (N + 1) × Fin (N + 1)) × Fin 32), p = chiralP N ∨ p = chiralQ N →
      X.G *ᵥ Pi.single p 1 = Pi.single p 1 := by
    rintro p hp
    ext ⟨i, j, k⟩
    rw [mulVec_single]
    show (gamB ⊗ₖ ((1 : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℂ) ⊗ₖ GF)) (i, j, k) p * 1 = _
    rcases hp with rfl | rfl <;>
      simp only [chiralP, chiralQ, kroneckerMap_apply, GF, diagonal_apply, Matrix.one_apply, Pi.single_apply,
        Prod.mk.injEq, mul_one] <;>
      fin_cases i <;> by_cases hj : j = (0, 0) <;> by_cases hk : k = 16 <;> by_cases hk' : k = 8 <;>
        simp_all [gamB, grade_16, grade_8]
  refine ⟨hG _ (Or.inl rfl), hG _ (Or.inr rfl), ?_⟩
  rw [RealEvenData.form_eq, mulVec_single, single_dotProduct, one_mul]
  show (X.Uᴴ * X.D) (chiralP N) (chiralQ N) * 1 = _
  rw [mul_one]
  exact UhD_chiral_entry nab D

end CCM.Fuzzy
