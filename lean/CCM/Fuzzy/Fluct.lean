import CCM.Fuzzy.Action

/-!
# Inner fluctuations of the fuzzy `(0,4) × F` model (link 5, `§11 P2`, `P5`, `G2a`)

* `vac_oneForm_term` (`P2`): `π(m, a)[D, π(n, b)] = Σ_μ γ^μ ⊗ (L(m[L_μ, n]) ⊗ π_F(ab)) + γ_B ⊗ (L(mn) ⊗ π_F(a)[D_F, π_F(b)])`.
  A one-form has only `γ^μ` and `γ_B` Clifford components; the `γ^μ` part lies in the gauge carrier
  `L(M_N) ⊗ π_F(A_F)` and the `γ_B` part in `L(M_N) ⊗ Ω¹_{D_F}` (an `M_N`-valued Higgs). `oneForm_eq_cliffD`
  sums this over any one-form.
* `Fiber.Fields.fluct` (`P5`): fiberwise fluctuations `∇_μ + A_μ + J A_μ J⁻¹` (`A_μ` anti-Hermitian, even) and
  `Φ + h + J h J⁻¹` (`h` Hermitian, odd) are again admissible, so `cliffordData` makes them KO-2 data and
  `trace_four_norms` applies to them.
* `fuzzyFluct` (`G2a`): for any self-adjoint one-form `ω`, `D + ω + JωJ⁻¹` is a KO-2 datum
  (`RealEvenData.fluct`), it satisfies order one (`fuzzyFluct_orderOne`), and it is again in Clifford form
  with `∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹`, `Φ = 1 ⊗ D_F + B + J B J⁻¹` (`fuzzyFluct_D`).
* `orderOne_sum`: order one on elementary tensors extends to all finite sums, i.e. to the whole algebra.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  Linearity of the Clifford form -/

theorem kron_sum_right {ι κ μ ν σ : Type*} (A : Matrix ι κ ℂ) (s : Finset σ) (f : σ → Matrix μ ν ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kronecker_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, kronecker_add, ih]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem cliffD_add (nab nab' : Fin 4 → Matrix κ κ ℂ) (Φ Φ' : Matrix κ κ ℂ) :
    cliffD nab Φ + cliffD nab' Φ' = cliffD (fun μ => nab μ + nab' μ) (Φ + Φ') := by
  simp only [cliffD, kronecker_add, Finset.sum_add_distrib]; abel

theorem cliffD_sum {σ : Type*} (s : Finset σ) (A : σ → Fin 4 → Matrix κ κ ℂ) (B : σ → Matrix κ κ ℂ) :
    ∑ i ∈ s, cliffD (A i) (B i) = cliffD (fun μ => ∑ i ∈ s, A i μ) (∑ i ∈ s, B i) := by
  simp only [cliffD, kron_sum_right, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- Order one on elementary tensors extends to finite sums (the whole algebra). -/
theorem orderOne_sum {ι α β σ τ : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℂ}
    {π : α → Matrix ι ι ℂ} {πo : β → Matrix ι ι ℂ} (h1 : ∀ x y, Commute (D * π x - π x * D) (πo y))
    (s : Finset σ) (x : σ → α) (t : Finset τ) (y : τ → β) :
    Commute (D * ∑ i ∈ s, π (x i) - (∑ i ∈ s, π (x i)) * D) (∑ j ∈ t, πo (y j)) := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => h1 _ _

/-! ## §2  Fiberwise fluctuations stay admissible -/

/-- A fiber as an even real datum with `D = 0` (to reuse `jc`). -/
noncomputable def Fiber.toData (F : Fiber κ) : RealEvenData κ where
  D := 0
  G := F.G
  U := F.U
  ε := 1
  ε' := 1
  ε'' := -1
  D_herm := conjTranspose_zero
  G_herm := F.G_herm
  G_sq := F.G_sq
  odd := by simp
  J_D := by simp [conjM_zero]
  J_G := by rw [F.J_G, neg_one_smul]
  J_sq := by rw [F.J_sq, one_smul]
  U_unit := F.U_unit

/-- `J_F A J_F⁻¹` on the fiber. -/
noncomputable def Fiber.jF (F : Fiber κ) (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := F.toData.jc A

theorem Fiber.jF_G (F : Fiber κ) : F.jF F.G = -F.G := by
  show F.U * conjM F.G * F.Uᴴ = -F.G
  have u : F.U * F.Uᴴ = 1 := F.toData.U_unit'
  rw [F.J_G, neg_mul, Matrix.mul_assoc, u, Matrix.mul_one]

theorem Fiber.U_conj_jF (F : Fiber κ) (A : Matrix κ κ ℂ) : F.U * conjM (F.jF A) = A * F.U := by
  show F.toData.U * conjM (F.toData.jc A) = A * F.toData.U
  simp only [RealEvenData.jc, conjM_mul, F.toData.conjM_U, F.toData.conjM_Uh, conjM_conjM, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Matrix.mul_assoc, RealEvenData.UUh_mul]
  simp [Fiber.toData]

theorem Fiber.jF_mul_U (F : Fiber κ) (A : Matrix κ κ ℂ) : F.jF A * F.U = F.U * conjM A := F.toData.jc_mul_U A

/-- Even operators stay even under `J_F` (`J_F G J_F⁻¹ = −G`). -/
theorem Fiber.jF_even (F : Fiber κ) {A : Matrix κ κ ℂ} (h : F.G * A = A * F.G) : F.G * F.jF A = F.jF A * F.G := by
  have e := congrArg F.jF h
  simp only [Fiber.jF, RealEvenData.jc_mul] at e
  have g : F.toData.jc F.G = -F.G := F.jF_G
  rw [g, neg_mul, mul_neg] at e
  exact neg_injective e

/-- Odd operators stay odd under `J_F`. -/
theorem Fiber.jF_odd (F : Fiber κ) {A : Matrix κ κ ℂ} (h : F.G * A + A * F.G = 0) :
    F.G * F.jF A + F.jF A * F.G = 0 := by
  have e := congrArg F.jF h
  simp only [Fiber.jF, F.toData.jc_add, RealEvenData.jc_mul] at e
  have g : F.toData.jc F.G = -F.G := F.jF_G
  have z : F.toData.jc 0 = 0 := by simp [RealEvenData.jc, conjM_zero]
  rw [g, z, neg_mul, mul_neg, ← neg_add, neg_eq_zero] at e
  exact e

/-- ★ **Fluctuated fields are admissible.** `∇_μ + A_μ + J A_μ J⁻¹` with `A_μ` anti-Hermitian and even, and
`Φ + h + J h J⁻¹` with `h` Hermitian and odd. -/
theorem Fiber.Fields.fluct {F : Fiber κ} {nab : Fin 4 → Matrix κ κ ℂ} {Φ : Matrix κ κ ℂ} (hF : F.Fields nab Φ)
    (A : Fin 4 → Matrix κ κ ℂ) (hA : ∀ μ, (A μ)ᴴ = -A μ) (hAe : ∀ μ, F.G * A μ = A μ * F.G)
    (h : Matrix κ κ ℂ) (hh : hᴴ = h) (hho : F.G * h + h * F.G = 0) :
    F.Fields (fun μ => nab μ + A μ + F.jF (A μ)) (Φ + h + F.jF h) where
  nab_anti μ := by
    rw [conjTranspose_add, conjTranspose_add, hF.nab_anti, hA, Fiber.jF, ← RealEvenData.jc_conjTranspose, hA]
    simp only [RealEvenData.jc, conjM_neg, Matrix.mul_neg, Matrix.neg_mul]
    abel
  nab_even μ := by
    simp only [Matrix.mul_add, Matrix.add_mul, hF.nab_even, hAe, F.jF_even (hAe μ)]
  nab_J μ := by
    rw [conjM_add, conjM_add, Matrix.mul_add, Matrix.mul_add, hF.nab_J, F.U_conj_jF, Matrix.add_mul,
      Matrix.add_mul, F.jF_mul_U]
    abel
  Φ_herm := by rw [conjTranspose_add, conjTranspose_add, hF.Φ_herm, hh, Fiber.jF, ← RealEvenData.jc_conjTranspose, hh]
  Φ_odd := by
    have e := F.jF_odd hho
    calc F.G * (Φ + h + F.jF h) + (Φ + h + F.jF h) * F.G
        = (F.G * Φ + Φ * F.G) + (F.G * h + h * F.G) + (F.G * F.jF h + F.jF h * F.G) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
      _ = 0 := by rw [hF.Φ_odd, hho, e, add_zero, add_zero]
  Φ_J := by
    rw [conjM_add, conjM_add, Matrix.mul_add, Matrix.mul_add, hF.Φ_J, F.U_conj_jF, Matrix.add_mul,
      Matrix.add_mul, F.jF_mul_U]
    abel

/-! ## §3  One-forms of the vacuum (`P2`) -/

variable {N : ℕ}

theorem bimodLCCM_mul (a b : AFinite) : bimodLCCM (a * b) = bimodLCCM a * bimodLCCM b :=
  LinearMap.ext fun x => by simp [bimodLCCM, prodEnd_apply, L, map_mul, mul_assoc]

theorem piF_mul (a b : AFinite) : piF (a * b) = piF a * piF b := by
  rw [piF, piF, piF, bimodLCCM_mul, fmat_mul (bimodLCCM_csmul a)]

theorem vacNab_comm (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) :
    vacNab L μ * pM n b - pM n b * vacNab L μ = ((L μ * n - n * L μ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ piF b := by
  rw [vacNab, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kron_sub_left,
    adL_comm_left]

theorem vacPhi_comm (D : HFGen →ₗ[ℝ] HFGen) (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) :
    vacPhi N D * pM n b - pM n b * vacPhi N D =
      (n ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (fmat D * piF b - piF b * fmat D) := by
  rw [vacPhi, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kron_sub_right]

/-- The gauge component of `π(m, a)[D, π(n, b)]`: `L(m[L_μ, n]) ⊗ π_F(ab)`. -/
noncomputable def oneA (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite)
    (μ : Fin 4) : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  ((m * (L μ * n - n * L μ)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ piF (a * b)

/-- The Higgs component: `L(mn) ⊗ π_F(a)[D_F, π_F(b)]`. -/
noncomputable def oneB (D : HFGen →ₗ[ℝ] HFGen) (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  ((m * n) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (piF a * (fmat D * piF b - piF b * fmat D))

section Vac
variable (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
  (h : IsCCMDirac D)

/-- ★ **`P2`: a one-form has only `γ^μ` (gauge) and `γ_B` (Higgs) components.** -/
theorem vac_oneForm_term (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    piC m a * ((vacData N L hL D h).D * piC n b - piC n b * (vacData N L hL D h).D) =
      cliffD (oneA L m n a b) (oneB D m n a b) := by
  show piC m a * (cliffD (vacNab L) (vacPhi N D) * piC n b - piC n b * cliffD (vacNab L) (vacPhi N D)) = _
  rw [piC, piC, cliffD_comm, vacPhi_comm]
  simp_rw [vacNab_comm]
  rw [Matrix.mul_add, Finset.mul_sum]
  simp only [← mul_kronecker_mul, Matrix.one_mul, oneA, oneB, cliffD, piF_mul, pM]

/-- The one-form `Σᵢ π(xᵢ)[D, π(yᵢ)]` with `xᵢ = (mᵢ, aᵢ)`, `yᵢ = (nᵢ, bᵢ)`. -/
noncomputable def vacOneForm {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) :=
  oneForm (fun p : Matrix (Fin N) (Fin N) ℂ × AFinite => piC p.1 p.2) (vacData N L hL D h).D s x y

theorem oneForm_eq_cliffD {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) :
    vacOneForm L hL h s x y =
      cliffD (fun μ => ∑ i ∈ s, oneA L (x i).1 (y i).1 (x i).2 (y i).2 μ) (∑ i ∈ s, oneB D (x i).1 (y i).1 (x i).2 (y i).2) := by
  rw [vacOneForm, oneForm, ← cliffD_sum]
  exact Finset.sum_congr rfl fun i _ => vac_oneForm_term L hL h _ _ _ _

/-! ## §4  The fluctuated Dirac operator (`G2a`) -/

theorem vacData_ε : (vacData N L hL D h).ε = -1 := rfl
theorem vacData_ε' : (vacData N L hL D h).ε' = 1 := rfl
theorem vacData_ε'' : (vacData N L hL D h).ε'' = -1 := rfl

theorem vacOneForm_odd {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) :
    (vacData N L hL D h).G * vacOneForm L hL h s x y + vacOneForm L hL h s x y * (vacData N L hL D h).G = 0 :=
  oneForm_odd (π := fun p : Matrix (Fin N) (Fin N) ℂ × AFinite => piC p.1 p.2) (vacData N L hL D h).odd
    (fun p => vac_even L hL h p.1 p.2) s x y

/-- ★★ **`D_A = D + ω + JωJ⁻¹`** for a self-adjoint one-form `ω`: an even real datum of KO-dimension 2. -/
noncomputable def fuzzyFluct {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite)
    (hω : (vacOneForm L hL h s x y)ᴴ = vacOneForm L hL h s x y) :
    RealEvenData (Fin 4 × ((Fin N × Fin N) × Fin 32)) :=
  (vacData N L hL D h).fluct (by rw [vacData_ε]; norm_num) (vacData_ε' L hL h) (by rw [vacData_ε'']; norm_num)
    (vacOneForm L hL h s x y) hω (vacOneForm_odd L hL h s x y)

theorem fuzzyFluct_signs {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) (hω) :
    (fuzzyFluct L hL h s x y hω).ε = -1 ∧ (fuzzyFluct L hL h s x y hω).ε' = 1 ∧
      (fuzzyFluct L hL h s x y hω).ε'' = -1 := ⟨rfl, rfl, rfl⟩

/-- ★★ **Order one survives the fluctuation.** -/
theorem fuzzyFluct_orderOne {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) (hω)
    (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    Commute ((fuzzyFluct L hL h s x y hω).D * piC m a - piC m a * (fuzzyFluct L hL h s x y hω).D) (piCo n b) :=
  fluct_orderOne (vacData N L hL D h) (π := fun p : Matrix (Fin N) (Fin N) ℂ × AFinite => piC p.1 p.2)
    (πo := fun p : Matrix (Fin N) (Fin N) ℂ × AFinite => piCo p.1 p.2) (fun p => (p.1ᴴ, star p.2))
    (fun p => vac_pi_eq_jc L hL h p.1 p.2) (fun p q => vac_orderZero p.1 q.1 p.2 q.2)
    (fun p q => vac_orderOne L hL h p.1 q.1 p.2 q.2) s x y (m, a) (n, b)

/-- ★★ **`D_A` is again in Clifford form**: `∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹`, `Φ = 1 ⊗ D_F + B + J B J⁻¹`. -/
theorem fuzzyFluct_D {σ : Type*} (s : Finset σ) (x y : σ → Matrix (Fin N) (Fin N) ℂ × AFinite) (hω) :
    let A := fun μ => ∑ i ∈ s, oneA L (x i).1 (y i).1 (x i).2 (y i).2 μ
    let B := ∑ i ∈ s, oneB D (x i).1 (y i).1 (x i).2 (y i).2
    (fuzzyFluct L hL h s x y hω).D =
      cliffD (fun μ => vacNab L μ + A μ + (fiberMF N).jF (A μ)) (vacPhi N D + B + (fiberMF N).jF B) := by
  intro A B
  show cliffD (vacNab L) (vacPhi N D) + vacOneForm L hL h s x y + (vacData N L hL D h).jc (vacOneForm L hL h s x y) = _
  rw [oneForm_eq_cliffD, vacData, cliffordData_jc, cliffD_add, cliffD_add]
  rfl

end Vac

end CCM.Fuzzy
