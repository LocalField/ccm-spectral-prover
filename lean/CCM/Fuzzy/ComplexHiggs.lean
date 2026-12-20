import CCM.Fuzzy.ComplexCarrier
import CCM.Fuzzy.RealHiggs

/-!
# The complex model's Higgs carrier has real dimension `8N²` (CLAIMS: measured → proved)

The complex model's Higgs carrier is `higgsAlg N D = span_ℂ {x[Φ⁰, y] : x, y ∈ fiberAlg N}` (`Gauge.lean`), and the
Higgs fields are its Hermitian elements. Its real dimension was measured at 8 (N = 1) and 32 (N = 2).

* §1 `oneFormSpan_eq_range`: the complex span of the finite one-forms `π_F(a)[D(Y), π_F(b)]` is
  `{Ω(P₁, P₂) : P₁, P₂ ∈ M₂(ℂ)}` (`oneForm_F`, `RealHiggs.lean`: `P₁, P₂` are quaternions, which span `M₂(ℂ)` over ℂ).
  `omegaC_injective`: `(P₁, P₂) ↦ Ω(P₁, P₂)` is injective when an up-type Yukawa (`Y_ν` or `Y_u`) and a down-type
  Yukawa (`Y_e` or `Y_d`) are nonzero. In the real form one nonzero Yukawa suffices, because a quaternion's two rows
  determine each other; over ℂ the rows of `P₁` (and the columns of `P₂`) are independent, so each side needs its own
  Yukawa. `finrank_oneFormSpan`: 8.
* §2 `higgsAlg_eq_range`: `higgsAlg N (D(Y)) ≅ M_N(oneFormSpan Y)`, so `dim_ℂ = 8N²`.
* §3 `finrank_herm_of_star_closed`; ★ `finrank_hermHiggs`: the Hermitian Higgs carrier has real dimension `8N²`.
-/

open Matrix Compatibility.NCG Module
open scoped Kronecker

namespace CCM.Fuzzy

theorem kron_sub' {l m n p : Type*} (A : Matrix l m ℂ) (B C : Matrix n p ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext i j; simp [kroneckerMap_apply, mul_sub]

/-! ## §1  The finite one-forms over ℂ -/

theorem blkB_csmul (c : ℂ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) :
    blkB (c • P₁) (c • P₂) yU yD = c • blkB P₁ P₂ yU yD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blkB, lowBlk, upBlk] <;> ring

theorem omegaF_csmulP (c : ℂ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (x : HFGen) :
    omegaF (c • P₁) (c • P₂) Y x = c • omegaF P₁ P₂ Y x := by
  refine Prod.ext ?_ ?_
  · simp only [omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply, add_zero,
      blkB_csmul, Matrix.smul_mul, Prod.smul_fst, smul_add]
  · simp [omegaF, mk4_apply]

theorem fmat_omegaF_csmul (c : ℂ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) :
    fmat (omegaF (c • P₁) (c • P₂) Y) = c • fmat (omegaF P₁ P₂ Y) := by
  ext v u
  rw [Matrix.smul_apply, smul_eq_mul]
  show ccoef v (omegaF (c • P₁) (c • P₂) Y (cu u)) = c * ccoef v (omegaF P₁ P₂ Y (cu u))
  rw [omegaF_csmulP, ccoef_csmul]

/-- `(P₁, P₂) ↦ Ω(P₁, P₂)`, complex-linear. -/
noncomputable def omegaC (Y : Yukawa) :
    Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 32) (Fin 32) ℂ where
  toFun p := fmat (omegaF p.1 p.2 Y)
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, omegaF_add, fmat_add]
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    exact fmat_omegaF_csmul c p.1 p.2 Y

theorem omegaC_apply (Y : Yukawa) (p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) :
    omegaC Y p = fmat (omegaF p.1 p.2 Y) := rfl

/-- The complex span of the finite one-forms `π_F(a)[D(Y), π_F(b)]`. -/
noncomputable def oneFormSpan (Y : Yukawa) : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ) :=
  Submodule.span ℂ (Set.range fun p : AFinite × AFinite =>
    piF p.1 * (fmat (diracY Y) * piF p.2 - piF p.2 * fmat (diracY Y)))

theorem dg_one : dg 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [dg]
theorem dg_zero : dg 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [dg]

theorem gen_mem (Y : Yukawa) (a b : AFinite) : omegaC Y (P1 a b, P2 a b) ∈ oneFormSpan Y := by
  rw [omegaC_apply, ← fmat_oneForm]
  exact Submodule.subset_span ⟨(a, b), rfl⟩

theorem omegaC_left_mem (Y : Yukawa) (q : Quaternion ℝ) : omegaC Y (quatM2 q, 0) ∈ oneFormSpan Y := by
  have h := gen_mem Y ((1, 0, 0) : AFinite) ((0, q, 0) : AFinite)
  have e1 : P1 ((1, 0, 0) : AFinite) ((0, q, 0) : AFinite) = quatM2 q := by simp [P1, dg_one, dg_zero]
  have e2 : P2 ((1, 0, 0) : AFinite) ((0, q, 0) : AFinite) = 0 := by simp [P2]
  rwa [e1, e2] at h

theorem omegaC_right_mem (Y : Yukawa) (q : Quaternion ℝ) : omegaC Y (0, quatM2 q) ∈ oneFormSpan Y := by
  have h := gen_mem Y ((0, -q, 0) : AFinite) ((0, 1, 0) : AFinite)
  have e1 : P1 ((0, -q, 0) : AFinite) ((0, 1, 0) : AFinite) = 0 := by simp [P1, dg_zero]
  have e2 : P2 ((0, -q, 0) : AFinite) ((0, 1, 0) : AFinite) = quatM2 q := by
    show -(quatM2 (-q) * (quatM2 1 - dg 0)) = quatM2 q
    rw [dg_zero, sub_zero, map_one, mul_one, map_neg]
    ext i j
    simp
  rwa [e1, e2] at h

theorem oneFormSpan_eq_range (Y : Yukawa) : oneFormSpan Y = LinearMap.range (omegaC Y) := by
  apply le_antisymm
  · rw [oneFormSpan, Submodule.span_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(P1 a b, P2 a b), (fmat_oneForm Y a b).symm⟩
  · rintro _ ⟨⟨Q₁, Q₂⟩, rfl⟩
    have hL : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, omegaC Y (Q, 0) ∈ oneFormSpan Y := fun Q => by
      have e : ((Q, 0) : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
          = ((Q 0 0 + Q 1 1) / 2) • (quatM2 ⟨1, 0, 0, 0⟩, 0) + ((Q 0 0 - Q 1 1) / (2 * Complex.I)) • (quatM2 ⟨0, 1, 0, 0⟩, 0)
            + ((Q 0 1 - Q 1 0) / 2) • (quatM2 ⟨0, 0, 1, 0⟩, 0)
            + ((Q 0 1 + Q 1 0) / (2 * Complex.I)) • (quatM2 ⟨0, 0, 0, 1⟩, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, Prod.smul_fst]; exact M2_decomp Q
        · simp
      rw [e]
      simp only [map_add, map_smul]
      repeat' first
        | exact omegaC_left_mem Y _
        | apply Submodule.add_mem
        | apply Submodule.smul_mem
    have hR : ∀ Q : Matrix (Fin 2) (Fin 2) ℂ, omegaC Y (0, Q) ∈ oneFormSpan Y := fun Q => by
      have e : ((0, Q) : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)
          = ((Q 0 0 + Q 1 1) / 2) • (0, quatM2 ⟨1, 0, 0, 0⟩) + ((Q 0 0 - Q 1 1) / (2 * Complex.I)) • (0, quatM2 ⟨0, 1, 0, 0⟩)
            + ((Q 0 1 - Q 1 0) / 2) • (0, quatM2 ⟨0, 0, 1, 0⟩)
            + ((Q 0 1 + Q 1 0) / (2 * Complex.I)) • (0, quatM2 ⟨0, 0, 0, 1⟩) := by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_add, Prod.smul_snd]; exact M2_decomp Q
      rw [e]
      simp only [map_add, map_smul]
      repeat' first
        | exact omegaC_right_mem Y _
        | apply Submodule.add_mem
        | apply Submodule.smul_mem
    have split : ((Q₁, Q₂) : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) = (Q₁, 0) + (0, Q₂) := by simp
    show omegaC Y (Q₁, Q₂) ∈ oneFormSpan Y
    rw [split, map_add]
    exact Submodule.add_mem _ (hL Q₁) (hR Q₂)

/-- The lepton-column entries of `Ω`. -/
theorem fmat_omegaF_lep (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (i j : Fin 4) :
    fmat (omegaF P₁ P₂ Y) (cIdx 0 i 0) (cIdx 0 j 0) = blkB P₁ P₂ Y.nu Y.e i j := by
  show ccoef (cIdx 0 i 0) (omegaF P₁ P₂ Y (cu (cIdx 0 j 0))) = _
  rw [cu_cIdx]
  simp only [omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply,
    add_zero, ccoef, if_pos (cIdx_zero_lt i 0), cRow_cIdx, cCol_cIdx]
  simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, e00, ePc]
  fin_cases j <;> simp

/-- The quark-column entries of `Ω`. -/
theorem fmat_omegaF_quark (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (i j : Fin 4) :
    fmat (omegaF P₁ P₂ Y) (cIdx 0 i 1) (cIdx 0 j 1) = blkB P₁ P₂ Y.u Y.d i j := by
  show ccoef (cIdx 0 i 1) (omegaF P₁ P₂ Y (cu (cIdx 0 j 1))) = _
  rw [cu_cIdx]
  simp only [omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply,
    add_zero, ccoef, if_pos (cIdx_zero_lt i 1), cRow_cIdx, cCol_cIdx]
  simp [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, e00, ePc]
  fin_cases j <;> simp

/-- ★ `Ω` is injective when an up-type and a down-type Yukawa are nonzero. -/
theorem omegaC_injective (Y : Yukawa) (hU : Y.nu ≠ 0 ∨ Y.u ≠ 0) (hD : Y.e ≠ 0 ∨ Y.d ≠ 0) :
    Function.Injective (omegaC Y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨P₁, P₂⟩ h
  have h0 : fmat (omegaF P₁ P₂ Y) = 0 := h
  have L : ∀ i j, blkB P₁ P₂ Y.nu Y.e i j = 0 := fun i j => by
    rw [← fmat_omegaF_lep, h0]; rfl
  have Q : ∀ i j, blkB P₁ P₂ Y.u Y.d i j = 0 := fun i j => by
    rw [← fmat_omegaF_quark, h0]; rfl
  have rowU : ∀ j : Fin 2, P₁ 0 j = 0 := fun j => by
    have l := L 2 j.castSucc.castSucc; have q := Q 2 j.castSucc.castSucc
    fin_cases j <;> simp [blkB, lowBlk, upBlk] at l q <;> rcases hU with h | h <;> simp_all
  have rowD : ∀ j : Fin 2, P₁ 1 j = 0 := fun j => by
    have l := L 3 j.castSucc.castSucc; have q := Q 3 j.castSucc.castSucc
    fin_cases j <;> simp [blkB, lowBlk, upBlk] at l q <;> rcases hD with h | h <;> simp_all
  have colU : ∀ i : Fin 2, P₂ i 0 = 0 := fun i => by
    have l := L i.castSucc.castSucc 2; have q := Q i.castSucc.castSucc 2
    fin_cases i <;> simp [blkB, lowBlk, upBlk] at l q <;> rcases hU with h | h <;> simp_all
  have colD : ∀ i : Fin 2, P₂ i 1 = 0 := fun i => by
    have l := L i.castSucc.castSucc 3; have q := Q i.castSucc.castSucc 3
    fin_cases i <;> simp [blkB, lowBlk, upBlk] at l q <;> rcases hD with h | h <;> simp_all
  refine Prod.ext ?_ ?_
  · ext i j; fin_cases i
    · exact rowU j
    · exact rowD j
  · ext i j; fin_cases j
    · exact colU i
    · exact colD i

/-- ★ **The complex span of the finite one-forms has dimension 8** (an up-type and a down-type Yukawa nonzero). -/
theorem finrank_oneFormSpan (Y : Yukawa) (hU : Y.nu ≠ 0 ∨ Y.u ≠ 0) (hD : Y.e ≠ 0 ∨ Y.d ≠ 0) :
    finrank ℂ (oneFormSpan Y) = 8 := by
  rw [oneFormSpan_eq_range, LinearMap.finrank_range_of_inj (omegaC_injective Y hU hD)]
  simp [Module.finrank_prod, Module.finrank_matrix]


/-! ## §2  `higgsAlg N (D(Y)) ≅ M_N(oneFormSpan Y)` -/

variable {N : ℕ}

/-- `((a, b), f), ((c, d), g) ↦ δ_bd · M_ac(f, g)` for a matrix with entries in a complex space `W` of `32 × 32`
matrices (`psiW` is the case `W = piFSpan`). -/
noncomputable def psiSub (W : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ)) (N : ℕ) :
    Matrix (Fin N) (Fin N) W →ₗ[ℂ] Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun M := fun x y => if x.1.2 = y.1.2 then ((M x.1.1 y.1.1 : W) : Matrix (Fin 32) (Fin 32) ℂ) x.2 y.2 else 0
  map_add' M M' := by
    ext x y
    simp only [Matrix.add_apply, Submodule.coe_add]
    split_ifs <;> simp
  map_smul' c M := by
    ext x y
    simp only [Matrix.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    split_ifs <;> simp

theorem psiSub_apply (W : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ)) (M : Matrix (Fin N) (Fin N) W)
    (a b c d : Fin N) (f g : Fin 32) :
    psiSub W N M ((a, b), f) ((c, d), g) = if b = d then ((M a c : W) : Matrix (Fin 32) (Fin 32) ℂ) f g else 0 :=
  rfl

theorem psiSub_injective (W : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ)) : Function.Injective (psiSub W N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  ext a c f g
  have := congrFun (congrFun hM ((a, a), f)) ((c, a), g)
  rw [psiSub_apply, if_pos rfl] at this
  simpa using this

theorem psiSub_eq_sum (W : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ)) (M : Matrix (Fin N) (Fin N) W) :
    psiSub W N M = ∑ i, ∑ j,
      (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ ((M i j : W) : Matrix (Fin 32) (Fin 32) ℂ) := by
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [psiSub_apply]
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · simp [hbd, ite_and, Finset.sum_ite_eq']
  · simp [hbd]

theorem kron_mem_range_psiSub (W : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ)) (m : Matrix (Fin N) (Fin N) ℂ)
    {w : Matrix (Fin 32) (Fin 32) ℂ} (hw : w ∈ W) :
    (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ w ∈ LinearMap.range (psiSub W N) := by
  refine ⟨fun i j => m i j • ⟨w, hw⟩, ?_⟩
  ext ⟨⟨i, b⟩, f⟩ ⟨⟨j, d⟩, g⟩
  rw [psiSub_apply]
  simp only [kroneckerMap_apply, Matrix.one_apply, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `π(m ⊗ a) [Φ⁰, π(n ⊗ b)] = (mn ⊗ 1) ⊗ π_F(a)[D, π_F(b)]`. -/
theorem pM_comm_vacPhi (D : HFGen →ₗ[ℝ] HFGen) (m n : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) :
    pM m a * (vacPhi N D * pM n b - pM n b * vacPhi N D)
      = ((m * n) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (piF a * (fmat D * piF b - piF b * fmat D)) := by
  simp only [pM, vacPhi]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← kron_sub', ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one]

theorem higgsAlg_eq_range (Y : Yukawa) :
    higgsAlg N (diracY Y) = LinearMap.range (psiSub (oneFormSpan Y) N) := by
  apply le_antisymm
  · rw [higgsAlg, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨⟨n, b⟩, rfl⟩ := hy'
      induction hx using Submodule.span_induction with
      | mem x hx' =>
        obtain ⟨⟨m, a⟩, rfl⟩ := hx'
        show pM m a * (vacPhi N (diracY Y) * pM n b - pM n b * vacPhi N (diracY Y)) ∈ _
        rw [pM_comm_vacPhi]
        exact kron_mem_range_psiSub _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)
      | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
      | add x x' _ _ h1 h2 => rw [Matrix.add_mul]; exact Submodule.add_mem _ h1 h2
      | smul c x _ h1 => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add y y' _ _ h1 h2 =>
      rw [show vacPhi N (diracY Y) * (y + y') - (y + y') * vacPhi N (diracY Y)
          = (vacPhi N (diracY Y) * y - y * vacPhi N (diracY Y)) + (vacPhi N (diracY Y) * y' - y' * vacPhi N (diracY Y))
          by rw [Matrix.mul_add, Matrix.add_mul]; abel, Matrix.mul_add]
      exact Submodule.add_mem _ h1 h2
    | smul c y _ h1 =>
      rw [show vacPhi N (diracY Y) * (c • y) - (c • y) * vacPhi N (diracY Y)
          = c • (vacPhi N (diracY Y) * y - y * vacPhi N (diracY Y))
          by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub], Matrix.mul_smul]
      exact Submodule.smul_mem _ _ h1
  · rintro _ ⟨M, rfl⟩
    rw [psiSub_eq_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    suffices h : ∀ w ∈ oneFormSpan Y,
        (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ w ∈ higgsAlg N (diracY Y) from h _ (M i j).2
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw' =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hw'
      have e := pM_comm_vacPhi (N := N) (diracY Y) (single i j 1) 1 a b
      rw [Matrix.mul_one] at e
      rw [← e]
      exact higgs_mem (pM_mem _ _) (pM_mem _ _)
    | zero => rw [kronecker_zero]; exact Submodule.zero_mem _
    | add x y _ _ h1 h2 => rw [kronecker_add]; exact Submodule.add_mem _ h1 h2
    | smul c x _ h1 => rw [kronecker_smul]; exact Submodule.smul_mem _ _ h1

/-- `dim_ℂ higgsAlg N (D(Y)) = 8 N²`. -/
theorem finrank_higgsAlg (Y : Yukawa) (hU : Y.nu ≠ 0 ∨ Y.u ≠ 0) (hD : Y.e ≠ 0 ∨ Y.d ≠ 0) (N : ℕ) :
    finrank ℂ (higgsAlg N (diracY Y)) = 8 * N * N := by
  rw [higgsAlg_eq_range, LinearMap.finrank_range_of_inj (psiSub_injective _)]
  show finrank ℂ (Fin N → Fin N → oneFormSpan Y) = _
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, finrank_oneFormSpan Y hU hD]
  ring

theorem oneFormSpan_star (Y : Yukawa) {w : Matrix (Fin 32) (Fin 32) ℂ} (hw : w ∈ oneFormSpan Y) :
    wᴴ ∈ oneFormSpan Y := by
  rw [oneFormSpan_eq_range] at hw ⊢
  obtain ⟨⟨P₁, P₂⟩, rfl⟩ := hw
  exact ⟨(P₂ᴴ, P₁ᴴ), (fmat_omegaF_conjTranspose P₁ P₂ Y).symm⟩

theorem higgsAlg_star (Y : Yukawa) {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hX : X ∈ higgsAlg N (diracY Y)) : Xᴴ ∈ higgsAlg N (diracY Y) := by
  rw [higgsAlg_eq_range] at hX ⊢
  obtain ⟨M, rfl⟩ := hX
  refine ⟨fun i j => ⟨((M j i : oneFormSpan Y) : Matrix (Fin 32) (Fin 32) ℂ)ᴴ, oneFormSpan_star Y (M j i).2⟩, ?_⟩
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [psiSub_apply, conjTranspose_apply, psiSub_apply]
  by_cases hbd : b = d
  · subst hbd; simp [conjTranspose_apply]
  · simp [hbd, Ne.symm hbd]

/-! ## §3  The Hermitian part -/

theorem mem_hermSub {A : Type*} [AddCommGroup A] [Module ℝ A] [StarAddMonoid A] [StarModule ℝ A] (x : A) :
    x ∈ selfAdjoint.submodule ℝ A ↔ star x = x := selfAdjoint.mem_iff

/-- For a star-closed complex space of matrices, the Hermitian part has real dimension `dim_ℂ` (multiplication by
`i` maps it onto the anti-Hermitian part). -/
theorem finrank_herm_of_star_closed {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Submodule ℂ (Matrix ι ι ℂ))
    (hV : ∀ x ∈ V, xᴴ ∈ V) :
    finrank ℝ ↥((V.restrictScalars ℝ) ⊓ selfAdjoint.submodule ℝ (Matrix ι ι ℂ)) = finrank ℂ V := by
  rw [← finrank_skew_of_star_closed V hV]
  have memV : ∀ (T : Submodule ℝ (Matrix ι ι ℂ)) (p : ↥((V.restrictScalars ℝ) ⊓ T)), (p : Matrix ι ι ℂ) ∈ V :=
    fun T p => (Submodule.mem_inf.1 p.2).1
  have herm : ∀ p : ↥((V.restrictScalars ℝ) ⊓ selfAdjoint.submodule ℝ (Matrix ι ι ℂ)),
      (p : Matrix ι ι ℂ)ᴴ = p := fun p => by
    have := (mem_hermSub _).1 (Submodule.mem_inf.1 p.2).2
    rwa [star_eq_conjTranspose] at this
  have skew : ∀ p : ↥((V.restrictScalars ℝ) ⊓ skewSub (Matrix ι ι ℂ)), (p : Matrix ι ι ℂ)ᴴ = -(p : Matrix ι ι ℂ) :=
    fun p => by
      have := (mem_skewSub _).1 (Submodule.mem_inf.1 p.2).2
      rwa [star_eq_conjTranspose] at this
  refine LinearEquiv.finrank_eq
    { toFun := fun h => ⟨Complex.I • (h : Matrix ι ι ℂ), Submodule.mem_inf.2 ⟨V.smul_mem _ (memV _ h), by
        rw [mem_skewSub, star_eq_conjTranspose, conjTranspose_I_smul, herm h]⟩⟩
      invFun := fun s => ⟨(-Complex.I) • (s : Matrix ι ι ℂ), Submodule.mem_inf.2 ⟨V.smul_mem _ (memV _ s), by
        rw [mem_hermSub, star_eq_conjTranspose]
        ext i j
        have hs := congrFun (congrFun (skew s) i) j
        simp only [conjTranspose_apply, Matrix.neg_apply] at hs
        simp only [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul', Complex.star_def, map_neg,
          Complex.conj_I, neg_neg]
        rw [← Complex.star_def, hs]
        ring⟩⟩
      map_add' := fun x y => Subtype.ext (by simp [smul_add])
      map_smul' := fun r x => Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
        rw [smul_comm])
      left_inv := fun h => Subtype.ext (by ext i j; simp; rw [← mul_assoc, Complex.I_mul_I]; ring)
      right_inv := fun s => Subtype.ext (by ext i j; simp; rw [← mul_assoc, Complex.I_mul_I]; ring) }

/-- The Hermitian Higgs carrier at `D(Y)`. -/
noncomputable def hermHiggs (N : ℕ) (Y : Yukawa) :
    Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  (higgsAlg N (diracY Y)).restrictScalars ℝ ⊓ selfAdjoint.submodule ℝ _

/-- ★★ **The complex model's Higgs carrier has real dimension `8N²`** when an up-type Yukawa (`Y_ν` or `Y_u`) and a
down-type Yukawa (`Y_e` or `Y_d`) are nonzero (measured 8 at N = 1 and 32 at N = 2). -/
theorem finrank_hermHiggs (N : ℕ) (Y : Yukawa) (hU : Y.nu ≠ 0 ∨ Y.u ≠ 0) (hD : Y.e ≠ 0 ∨ Y.d ≠ 0) :
    finrank ℝ (hermHiggs N Y) = 8 * N * N := by
  rw [hermHiggs, finrank_herm_of_star_closed _ (fun x hx => higgsAlg_star Y hx), finrank_higgsAlg Y hU hD]

end CCM.Fuzzy
