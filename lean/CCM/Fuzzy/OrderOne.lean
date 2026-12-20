import CCM.Fuzzy.Model

/-!
# Order zero, order one and evenness of the fuzzy `(0,4) × F` model (link 5)

The algebra is `M_N(ℂ) ⊗ A_F`. It acts on `(V ⊗ M_N(ℂ)) ⊗ H_F` by `π(m, a) = (1 ⊗ (m ⊗ 1)) ⊗ π_F(a)` (left
multiplication on `M_N`, `bimodLCCM` on `H_F`). The opposite action is `π°(n, b) = (1 ⊗ (1 ⊗ nᵀ)) ⊗ π°_F(b)`
(right multiplication on `M_N`, `bimodRCCM` on `H_F`).

The opposite action is **derived from `J`, not stipulated** (`fuzzy_J_opposite`): `J π(n*, b*) J⁻¹ = π°(n, b)`.
On `H_F` this needs `π_F` to be a `*`-map (`piWeak_star`, `piColour_star`). Before this file, the tree stated
`bimodRCCM b = J π(b*) J⁻¹` only in a docstring.

* `fuzzy_orderZero`, `fuzzy_even`, `fuzzy_orderOne`: for every `N`, every anti-Hermitian `L_μ` and every CCM
  `D_F`, the product satisfies order zero, `[γ, π] = 0` and order one, for all `m, n ∈ M_N(ℂ)` and
  `a, b ∈ A_F`. The generic step is `prod_orderOne`: order one passes to `D_B ⊗ 1 + γ_B ⊗ D_F` from order zero
  and order one of the factors and evenness of the base.
* Vacuity witness (`base_orderOne_needs_opposite`): with the **left** action in place of `π°`, order one
  fails already at `N = 2`. So the statement separates left from right; it is not a fact true of every
  pair of actions (`order_zero_general`'s failure mode).

In this file, order zero of the finite factor is `mul_assoc`: left and right multiplications commute. That
is all order zero says for a bimodule.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  Kronecker algebra and the generic product step -/

theorem kron_sub_left {ι κ μ ν : Type*} (A B : Matrix ι κ ℂ) (C : Matrix μ ν ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by ext; simp [kroneckerMap_apply, sub_mul]
theorem kron_sub_right {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B C : Matrix μ ν ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by ext; simp [kroneckerMap_apply, mul_sub]

section Generic
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- ★ **Order one passes to products.** If the base satisfies order zero and order one for `(a, b)` and
`γ_B` commutes with `a` and `b`, and the finite factor satisfies order zero and order one for `(p, q)`, then
`D = D_B ⊗ 1 + γ_B ⊗ D_F` satisfies order one for `(a ⊗ p, b ⊗ q)`. -/
theorem prod_orderOne {DB GB a b : Matrix ι ι ℂ} {DF p q : Matrix κ κ ℂ}
    (hB1 : (DB * a - a * DB) * b = b * (DB * a - a * DB)) (hB0 : a * b = b * a)
    (hGa : GB * a = a * GB) (hGb : GB * b = b * GB)
    (hF1 : (DF * p - p * DF) * q = q * (DF * p - p * DF)) (hF0 : p * q = q * p) :
    ((DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF) * (a ⊗ₖ p) - (a ⊗ₖ p) * (DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF)) *
        (b ⊗ₖ q) =
      (b ⊗ₖ q) *
        ((DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF) * (a ⊗ₖ p) - (a ⊗ₖ p) * (DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF)) := by
  have hc : (DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF) * (a ⊗ₖ p) - (a ⊗ₖ p) * (DB ⊗ₖ (1 : Matrix κ κ ℂ) + GB ⊗ₖ DF) =
      (DB * a - a * DB) ⊗ₖ p + (a * GB) ⊗ₖ (DF * p - p * DF) := by
    rw [add_mul, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hGa, kron_sub_left, kron_sub_right]
    abel
  have hZ : a * GB * b = b * (a * GB) := by rw [mul_assoc, hGb, ← mul_assoc, hB0, mul_assoc]
  rw [hc, add_mul, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    hB1, hF0, hF1, hZ]

end Generic

/-! ## §2  The finite factor in matrix form -/

theorem fmat_mul {S T : HFGen →ₗ[ℝ] HFGen} (hS : ∀ (c : ℂ) (x : HFGen), S (c • x) = c • S x) :
    fmat (S * T) = fmat S * fmat T := by
  ext v u
  have e : S (T (cu u)) = ∑ w, ccoef w (T (cu u)) • S (cu w) := by
    conv_lhs => rw [eq_sum_cu (T (cu u))]
    rw [map_sum]; simp only [hS]
  simp only [fmat, dc, Module.End.mul_apply, Matrix.mul_apply, e, ccoef_sum, ccoef_csmul]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

theorem fmat_sub (S T : HFGen →ₗ[ℝ] HFGen) : fmat (S - T) = fmat S - fmat T := by
  ext v u; simp only [fmat, Matrix.sub_apply, dc_sub]

theorem fmat_zero : fmat 0 = 0 := by ext v u; simp [fmat, dc, -ccoef_D_cu]

/-- `π_F(a)` and `π°_F(b)` as complex matrices. -/
noncomputable def piF (a : AFinite) : Matrix (Fin 32) (Fin 32) ℂ := fmat (bimodLCCM a)
noncomputable def piFo (b : AFinite) : Matrix (Fin 32) (Fin 32) ℂ := fmat (bimodRCCM b)

/-- Order one of the finite factor, in matrix form. -/
theorem fmat_orderOne {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (a b : AFinite) :
    (fmat D * piF a - piF a * fmat D) * piFo b = piFo b * (fmat D * piF a - piF a * fmat D) := by
  have hD : ∀ (c : ℂ) (x : HFGen), D (c • x) = c • D x := h.cLinear.map_csmul
  have hP := bimodLCCM_csmul a
  have hQ := bimodRCCM_csmul b
  have hX : ∀ (c : ℂ) (x : HFGen), (D * bimodLCCM a - bimodLCCM a * D) (c • x) =
      c • (D * bimodLCCM a - bimodLCCM a * D) x := by
    intro c x; simp only [LinearMap.sub_apply, Module.End.mul_apply, hP, hD, smul_sub]
  have e := congrArg fmat (h.orderOne a b)
  simp only [ringCommutator] at e
  rw [fmat_sub, fmat_mul hX, fmat_mul hQ, fmat_sub, fmat_mul hD, fmat_mul hP, fmat_zero] at e
  exact sub_eq_zero.mp e

theorem bimodLCCM_comm_bimodRCCM (a b : AFinite) :
    bimodLCCM a * bimodRCCM b = bimodRCCM b * bimodLCCM a :=
  LinearMap.ext fun x => by
    simp [bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, mul_assoc]

/-- Order zero of the finite factor (`mul_assoc`). -/
theorem fmat_orderZero (a b : AFinite) : piF a * piFo b = piFo b * piF a := by
  rw [piF, piFo, ← fmat_mul (bimodLCCM_csmul a), ← fmat_mul (bimodRCCM_csmul b), bimodLCCM_comm_bimodRCCM]

theorem fmat_gammaMixGen : fmat gammaMixGen = GF := by
  ext v u
  simp only [fmat, dc, GF, diagonal_apply, ccoef_gammaMixGen, ccoef_cu]
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h]

theorem gammaMixGen_csmul (c : ℂ) (x : HFGen) : gammaMixGen (c • x) = c • gammaMixGen x := by
  simp [gammaMixGen, prodEnd_apply, gammaF, L, R_op, Matrix.mul_smul, Matrix.smul_mul]

theorem commute_gammaMixGen_bimodLCCM (a : AFinite) :
    gammaMixGen * bimodLCCM a = bimodLCCM a * gammaMixGen := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · show chiralityMatrix * (piWeak a * x.1) = piWeak a * (chiralityMatrix * x.1)
    rw [← mul_assoc, ← mul_assoc, piWeak_apply, chirality_commute_weakMat]
  · show piColour a * x.2 * -chiralityMatrix = piColour a * (x.2 * -chiralityMatrix)
    rw [mul_assoc]

/-- `[γ_F, π_F(a)] = 0`. -/
theorem fmat_even (a : AFinite) : GF * piF a = piF a * GF := by
  rw [piF, ← fmat_gammaMixGen, ← fmat_mul gammaMixGen_csmul, ← fmat_mul (bimodLCCM_csmul a),
    commute_gammaMixGen_bimodLCCM]

/-! ## §3  The opposite action of `H_F` is `J`-induced -/

theorem quatM2_star (q : Quaternion ℝ) : quatM2 (star q) = (quatM2 q)ᴴ := by
  rw [quatM2_apply, quatM2_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qI, qJ, qK, conjTranspose_apply, Algebra.algebraMap_eq_smul_one, Complex.ext_iff]

theorem piWeak_star (b : AFinite) : piWeak (star b) = (piWeak b)ᴴ := by
  rw [piWeak_apply, piWeak_apply, Prod.snd_star, Prod.fst_star, Prod.fst_star, quatM2_star]
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat, conjTranspose_apply]

theorem piColour_star (b : AFinite) : piColour (star b) = (piColour b)ᴴ := by
  rw [piColour_apply, piColour_apply, Prod.snd_star, Prod.fst_star, Prod.snd_star]
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, conjTranspose_apply]

/-- ★ **`π°_F(b) = J π_F(b*) J⁻¹`.** The CCM right action is the one `J` induces. -/
theorem swapJ_bimodLCCM_star (b : AFinite) : swapJ * bimodLCCM (star b) = bimodRCCM b * swapJ := by
  refine LinearMap.ext fun x => ?_
  simp only [Module.End.mul_apply, bimodLCCM, bimodRCCM, prodEnd_apply, swapJ_apply, L, R_op,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, piWeak_star, piColour_star, conjTranspose_mul,
    conjTranspose_conjTranspose]

theorem fmat_J_opposite (b : AFinite) : UF * conjM (piF (star b)) = piFo b * UF :=
  UF_conj_fmat (swapJ_bimodLCCM_star b)

/-! ## §4  The base: left and right multiplication on `M_N(ℂ)` -/

variable {N : ℕ}

/-- `X ↦ mX` on `V ⊗ M_N(ℂ)`. -/
def piB (m : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin 4 × (Fin N × Fin N)) (Fin 4 × (Fin N × Fin N)) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ))

/-- `X ↦ Xn` on `V ⊗ M_N(ℂ)`. -/
def piBo (n : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin 4 × (Fin N × Fin N)) (Fin 4 × (Fin N × Fin N)) ℂ :=
  (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ nᵀ)

theorem adL_comm_left (L m : Matrix (Fin N) (Fin N) ℂ) :
    adL L * (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) - (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * adL L =
      (L * m - m * L) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  simp only [adL, Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    kron_sub_left]
  abel

/-- `[D_B, π_B(m)] = Σ_μ γ^μ ⊗ ([L_μ, m] ⊗ 1)`. -/
theorem base_comm_piB (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (m : Matrix (Fin N) (Fin N) ℂ) :
    (baseData N L hL).D * piB m - piB m * (baseData N L hL).D =
      ∑ μ, gam μ ⊗ₖ ((L μ * m - m * L μ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  show (∑ μ, gam μ ⊗ₖ adL (L μ)) * piB m - piB m * (∑ μ, gam μ ⊗ₖ adL (L μ)) = _
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [piB, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← kron_sub_right,
    adL_comm_left]

theorem base_orderOne (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (m n : Matrix (Fin N) (Fin N) ℂ) :
    ((baseData N L hL).D * piB m - piB m * (baseData N L hL).D) * piBo n =
      piBo n * ((baseData N L hL).D * piB m - piB m * (baseData N L hL).D) := by
  rw [base_comm_piB, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [piBo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem base_orderZero (m n : Matrix (Fin N) (Fin N) ℂ) : piB m * piBo n = piBo n * piB m := by
  simp only [piB, piBo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem base_even (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (m : Matrix (Fin N) (Fin N) ℂ) : (baseData N L hL).G * piB m = piB m * (baseData N L hL).G := by
  show (gamB ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) * piB m = piB m * (gamB ⊗ₖ 1)
  simp only [piB, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

theorem base_even_opp (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (n : Matrix (Fin N) (Fin N) ℂ) : (baseData N L hL).G * piBo n = piBo n * (baseData N L hL).G := by
  show (gamB ⊗ₖ (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) * piBo n = piBo n * (gamB ⊗ₖ 1)
  simp only [piBo, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- `J_B π_B(n*) J_B⁻¹ = π°_B(n)`: right multiplication is the action `J` induces. -/
theorem base_J_opposite (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ)
    (n : Matrix (Fin N) (Fin N) ℂ) :
    (baseData N L hL).U * conjM (piB nᴴ) = piBo n * (baseData N L hL).U := by
  have hn : conjM nᴴ = nᵀ := by ext i j; simp [conjTranspose_apply]
  show (CB ⊗ₖ Tm N) * conjM (piB nᴴ) = piBo n * (CB ⊗ₖ Tm N)
  rw [piB, piBo, conjM_kronecker, conjM_kronecker, conjM_one, conjM_one, hn, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Tm_kron]

/-- Vacuity witness: with the **left** action in place of `π°_B`, order one fails at `N = 2`. -/
theorem base_orderOne_needs_opposite :
    ∃ (L : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) (m n : Matrix (Fin 2) (Fin 2) ℂ),
      ((baseData 2 L hL).D * piB m - piB m * (baseData 2 L hL).D) * piB n ≠
        piB n * ((baseData 2 L hL).D * piB m - piB m * (baseData 2 L hL).D) := by
  let Lz : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  have hLz : Lzᴴ = -Lz := by ext i j; fin_cases i <;> fin_cases j <;> simp [Lz, conjTranspose_apply]
  let L : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun μ => if μ = 0 then Lz else 0
  have hL : ∀ μ, (L μ)ᴴ = -L μ := fun μ => by by_cases h : μ = 0 <;> simp [L, h, hLz]
  refine ⟨L, hL, !![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  rw [base_comm_piB] at h
  simp only [Fin.sum_univ_four, L, if_pos rfl, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, if_false, zero_mul, mul_zero, sub_self, zero_kronecker, kronecker_zero,
    add_zero, piB, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] at h
  have e := congrFun (congrFun h (0, (0, 0))) (2, (0, 0))
  simp [kroneckerMap_apply, gam, Lz, Matrix.mul_apply, Fin.sum_univ_two] at e

/-! ## §5  The product -/

/-- `π(m, a)` and `π°(n, b)` on `(V ⊗ M_N(ℂ)) ⊗ H_F`. -/
noncomputable def piP (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) := piB m ⊗ₖ piF a
noncomputable def piPo (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) := piBo n ⊗ₖ piFo b

variable (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
  (h : IsCCMDirac D)

/-- ★ **`π°(n, b) = J π(n*, b*) J⁻¹`** on the product. -/
theorem fuzzy_J_opposite (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) :
    (fuzzyData N L hL D h).U * conjM (piP nᴴ (star b)) = piPo n b * (fuzzyData N L hL D h).U := by
  show (CB ⊗ₖ Tm N ⊗ₖ UF) * conjM (piB nᴴ ⊗ₖ piF (star b)) = (piBo n ⊗ₖ piFo b) * (CB ⊗ₖ Tm N ⊗ₖ UF)
  rw [conjM_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, fmat_J_opposite]
  congr 1
  exact base_J_opposite L hL n

theorem fuzzy_orderZero (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    piP m a * piPo n b = piPo n b * piP m a := by
  rw [piP, piPo, ← mul_kronecker_mul, ← mul_kronecker_mul, base_orderZero, fmat_orderZero]

theorem fuzzy_even (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) :
    (fuzzyData N L hL D h).G * piP m a = piP m a * (fuzzyData N L hL D h).G := by
  show ((baseData N L hL).G ⊗ₖ GF) * (piB m ⊗ₖ piF a) = (piB m ⊗ₖ piF a) * ((baseData N L hL).G ⊗ₖ GF)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, base_even, fmat_even]

/-- ★★★ **Order one for the fuzzy `(0,4) × F` model**, for every `N`, every anti-Hermitian `L_μ`, every CCM
`D_F` (so every `θ ∈ ℝ¹⁰`), and all `m, n ∈ M_N(ℂ)`, `a, b ∈ A_F`. -/
theorem fuzzy_orderOne (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    ((fuzzyData N L hL D h).D * piP m a - piP m a * (fuzzyData N L hL D h).D) * piPo n b =
      piPo n b * ((fuzzyData N L hL D h).D * piP m a - piP m a * (fuzzyData N L hL D h).D) :=
  prod_orderOne (base_orderOne L hL m n) (base_orderZero m n) (base_even L hL m) (base_even_opp L hL n)
    (fmat_orderOne h a b) (fmat_orderZero a b)

end CCM.Fuzzy
