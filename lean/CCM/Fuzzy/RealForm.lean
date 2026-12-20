import CCM.Fuzzy.Gauge
import CCM.Fuzzy.SkewDim

/-!
# The real form `M_N(ℝ) ⊗ A_F` of the fuzzy `(0,4) × F` model (link 5)

Chamseddine–Connes take `C^∞(M, A_F)` with **real-valued** functions. The fuzzy analogue is the algebra `M_N(ℝ) ⊗ A_F`
with real antisymmetric `L_μ`. The complex model `M_N(ℂ) ⊗ A_F` instead has the complexified gauge algebra
`u(N) ⊕ u(N) ⊕ u(2N) ⊕ u(3N)` (dimension `15N²`, measured), where the scalar `i` crosses the tensor product.

* §1 `real*`: the axiom theorems of the complex model, specialised to real `L_μ` and real algebra elements
  (KO 2, order zero, order one, `J`-opposite).
* §2 `realAlg N = span_ℝ {L(m) ⊗ π_F(a) : m ∈ M_N(ℝ)}`, the range of `ψ : M_N(A_F) → End(M_N ⊗ H_F)`.
  `oneA_real`: the gauge component of a real one-form lies in `realAlg`. `realAlg_le_span_oneA`: conversely every
  element of `realAlg` is a sum of gauge components, as soon as some `[L_μ, n]` is invertible. At `N = 1` all gauge
  components vanish (`oneA_N1`); `exists_unit_commutator_two` gives an `N = 2` witness.
* §3 `finrank_skewReal`: the anti-Hermitian part of `realAlg` has dimension `12N² + N`, the dimension of
  `u(N) ⊕ sp(N) ⊕ u(3N)` (`SkewDim.lean`).
* §4 `finrank_skewRealU`: the unimodular condition `Tr_{H_F} A = 0` cuts it to `11N² + N`, a cut of `N²`.
* §5 `phys_injective`: `A ↦ A + JAJ⁻¹` is injective on it (no `J`-kernel, unlike the complex model's `i·1`), so the
  physical dimensions are `12N² + N` and `11N² + N`, and the cut is genuine: `13 → 12` at `N = 1`, as for
  Chamseddine–Connes.
-/

open Matrix Compatibility.NCG Module
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  Special cases of the complex model's theorems -/

/-- A real matrix as a complex one. -/
abbrev rc (m : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℂ := m.map (↑)

theorem rc_conjTranspose (m : Matrix (Fin N) (Fin N) ℝ) : (rc m)ᴴ = rc mᵀ := by
  ext i j; simp [rc, conjTranspose_apply]

theorem rc_mul (m n : Matrix (Fin N) (Fin N) ℝ) : rc (m * n) = rc m * rc n := by
  ext i j; simp [rc, Matrix.mul_apply]

theorem rc_sub (m n : Matrix (Fin N) (Fin N) ℝ) : rc (m - n) = rc m - rc n := by
  ext i j; simp [rc]

/-- Real `L_μ`, as complex matrices. -/
abbrev realL (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun μ => rc (Lr μ)

theorem realL_anti {Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ} (hLr : ∀ μ, (Lr μ)ᵀ = -Lr μ) (μ : Fin 4) :
    (realL Lr μ)ᴴ = -realL Lr μ := by
  rw [realL, rc_conjTranspose, hLr]; ext i j; simp [rc]

section Special
variable (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (hLr : ∀ μ, (Lr μ)ᵀ = -Lr μ)

/-- ★ The real-form model is an even real datum of KO-dimension 2 (`fuzzyModel` at real `L`). -/
noncomputable def realModel (θ : Fin 10 → ℝ) := fuzzyModel N (realL Lr) (realL_anti hLr) θ

theorem real_orderZero (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) : Commute (piC (rc m) a) (piCo (rc n) b) :=
  vac_orderZero (rc m) (rc n) a b

theorem real_orderOne {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) :
    Commute ((vacData N (realL Lr) (realL_anti hLr) D h).D * piC (rc m) a -
      piC (rc m) a * (vacData N (realL Lr) (realL_anti hLr) D h).D) (piCo (rc n) b) :=
  vac_orderOne (realL Lr) (realL_anti hLr) h (rc m) (rc n) a b

theorem real_J_opposite {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (n : Matrix (Fin N) (Fin N) ℝ) (b : AFinite) :
    (vacData N (realL Lr) (realL_anti hLr) D h).U * conjM (piC (rc nᵀ) (star b)) =
      piCo (rc n) b * (vacData N (realL Lr) (realL_anti hLr) D h).U := by
  rw [← rc_conjTranspose]; exact vac_J_opposite (realL Lr) (realL_anti hLr) h (rc n) b

end Special

/-! ## §2  The real carrier and the one-form carrier -/

theorem bimodLCCM_add (a b : AFinite) : bimodLCCM (a + b) = bimodLCCM a + bimodLCCM b :=
  LinearMap.ext fun x => by simp [bimodLCCM, prodEnd_apply, L, map_add, Matrix.add_mul]

theorem bimodLCCM_rsmul (r : ℝ) (a : AFinite) : bimodLCCM (r • a) = r • bimodLCCM a :=
  LinearMap.ext fun x => by simp [bimodLCCM, prodEnd_apply, L, map_smul, Matrix.smul_mul]

theorem fmat_add (S T : HFGen →ₗ[ℝ] HFGen) : fmat (S + T) = fmat S + fmat T := by
  ext v u; simp only [fmat, Matrix.add_apply, dc_add]

theorem fmat_rsmul (r : ℝ) (S : HFGen →ₗ[ℝ] HFGen) : fmat (r • S) = (r : ℂ) • fmat S := by
  ext v u; simp only [fmat, Matrix.smul_apply, dc_rsmul, smul_eq_mul]

/-- `π_F` as a real-linear map. -/
noncomputable def piFL : AFinite →ₗ[ℝ] Matrix (Fin 32) (Fin 32) ℂ where
  toFun := piF
  map_add' a b := by rw [piF, bimodLCCM_add, fmat_add]; rfl
  map_smul' r a := by rw [piF, bimodLCCM_rsmul, fmat_rsmul]; rfl

theorem kron_sum_left {ι κ μ ν σ : Type*} (s : Finset σ) (f : σ → Matrix ι κ ℂ) (B : Matrix μ ν ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_kronecker]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_kronecker, ih]

/-- `ψ(M) = Σ_ij (E_ij ⊗ 1_N) ⊗ π_F(M_ij)`, from `M_N(A_F)` to operators on `M_N ⊗ H_F`. -/
noncomputable def psi (N : ℕ) :
    Matrix (Fin N) (Fin N) AFinite →ₗ[ℝ] Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun M := ∑ i, ∑ j, pM (single i j 1) (M i j)
  map_add' M M' := by
    simp only [Matrix.add_apply, ← Finset.sum_add_distrib, pM]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show piF (M i j + M' i j) = piF (M i j) + piF (M' i j) from piFL.map_add _ _, kronecker_add]
  map_smul' r M := by
    simp only [Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum, pM]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show piF (r • M i j) = (r : ℂ) • piF (M i j) from piFL.map_smul _ _, kronecker_smul]
    ext p q; simp [Complex.real_smul]

/-- The real carrier. -/
noncomputable def realAlg (N : ℕ) := LinearMap.range (psi N)

theorem pM_rc_eq_psi (m : Matrix (Fin N) (Fin N) ℝ) (a : AFinite) : pM (rc m) a = psi N (fun i j => m i j • a) := by
  show pM (rc m) a = ∑ i, ∑ j, pM (single i j 1) (m i j • a)
  have hm : rc m = ∑ i, ∑ j, (m i j : ℂ) • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (rc m)]
    simp [rc, Matrix.smul_single]
  simp only [pM, hm, kron_sum_left, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show piF (m i j • a) = (m i j : ℂ) • piF a from piFL.map_smul _ _, smul_kronecker, smul_kronecker,
    kronecker_smul]

theorem pM_rc_mem (m : Matrix (Fin N) (Fin N) ℝ) (a : AFinite) : pM (rc m) a ∈ realAlg N :=
  ⟨_, (pM_rc_eq_psi m a).symm⟩

/-- `realAlg` is the real span of `L(m) ⊗ π_F(a)`, `m` real. -/
theorem realAlg_eq_span :
    realAlg N = Submodule.span ℝ (Set.range fun p : Matrix (Fin N) (Fin N) ℝ × AFinite => pM (rc p.1) p.2) := by
  apply le_antisymm
  · rintro _ ⟨M, rfl⟩
    show ∑ i, ∑ j, pM (single i j 1) (M i j) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have hmem : pM (single i j 1) (M i j) ∈
        Set.range fun p : Matrix (Fin N) (Fin N) ℝ × AFinite => pM (rc p.1) p.2 := by
      refine ⟨(single i j 1, M i j), ?_⟩
      show pM (rc (single i j 1)) (M i j) = pM (single i j 1) (M i j)
      congr 1; ext a b; simp only [rc, Matrix.map_apply, single_apply]; split_ifs <;> simp
    exact Submodule.subset_span hmem
  · rw [Submodule.span_le]; rintro _ ⟨⟨m, a⟩, rfl⟩; exact pM_rc_mem m a

/-- The gauge component of a real one-form lies in the real carrier. -/
theorem oneA_real (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) (μ : Fin 4) :
    oneA (realL Lr) (rc m) (rc n) a b μ = pM (rc (m * (Lr μ * n - n * Lr μ))) (a * b) := by
  rw [oneA, pM, rc_mul, rc_sub, rc_mul, rc_mul]

theorem oneA_real_mem (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite)
    (μ : Fin 4) : oneA (realL Lr) (rc m) (rc n) a b μ ∈ realAlg N := by
  rw [oneA_real]; exact pM_rc_mem _ _

/-- Conversely, when some `[L_μ, n₀]` has a left inverse, every element of the real carrier is a sum of gauge components
of real one-forms. -/
theorem realAlg_le_span_oneA (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ)
    (hinv : ∃ μ n₀ c, c * (Lr μ * n₀ - n₀ * Lr μ) = 1) :
    realAlg N ≤ Submodule.span ℝ (Set.range fun q : Fin 4 × Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ ×
      AFinite × AFinite => oneA (realL Lr) (rc q.2.1) (rc q.2.2.1) q.2.2.2.1 q.2.2.2.2 q.1) := by
  obtain ⟨μ, n₀, c, hc⟩ := hinv
  rw [realAlg_eq_span, Submodule.span_le]
  rintro _ ⟨⟨m, a⟩, rfl⟩
  refine Submodule.subset_span ⟨(μ, m * c, n₀, a, 1), ?_⟩
  simp only
  rw [oneA_real, mul_assoc, hc, mul_one, mul_one]

/-- At `N = 1` every gauge component vanishes: `[L_μ, n] = 0` for `1 × 1` matrices. -/
theorem oneA_N1 (L : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ) (m n : Matrix (Fin 1) (Fin 1) ℂ) (a b : AFinite) (μ : Fin 4) :
    oneA L m n a b μ = 0 := by
  have h : L μ * n - n * L μ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  rw [oneA, h, Matrix.mul_zero, zero_kronecker, zero_kronecker]

/-- At `N = 2` an invertible commutator exists (`L = [[0, 1], [−1, 0]]`, `n₀ = E₀₀`). -/
theorem exists_unit_commutator_two :
    ∃ (L n₀ c : Matrix (Fin 2) (Fin 2) ℝ), Lᵀ = -L ∧ c * (L * n₀ - n₀ * L) = 1 :=
  ⟨!![0, 1; -1, 0], !![1, 0; 0, 0], !![0, -1; -1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-! ## §3  The anti-Hermitian part of the real carrier has dimension `12N² + N` -/

theorem quatM2_injective : Function.Injective quatM2 := quatM2.toRingHom.injective

theorem eq_zero_of_piWeak_piColour {a : AFinite} (hW : piWeak a = 0) (hC : piColour a = 0) : a = 0 := by
  obtain ⟨l, q, m⟩ := a
  rw [piWeak_apply] at hW; rw [piColour_apply] at hC
  have hl : l = 0 := by simpa [colourMat] using congrFun (congrFun hC 0) 0
  have hm : m = 0 := by
    ext i j
    have := congrFun (congrFun hC i.succ) j.succ
    fin_cases i <;> fin_cases j <;> simpa [colourMat] using this
  have hq : quatM2 q = 0 := by
    ext i j
    have := congrFun (congrFun hW (Fin.castLE (by norm_num) i)) (Fin.castLE (by norm_num) j)
    fin_cases i <;> fin_cases j <;> simpa [weakMat] using this
  have hq' : q = 0 := quatM2_injective (by rw [hq, map_zero])
  simp [hl, hq', hm]

theorem bimodLCCM_eq_zero {a : AFinite} (h : bimodLCCM a = 0) : a = 0 := by
  have e := LinearMap.congr_fun h (1, 1)
  simp only [bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, Matrix.mul_one, LinearMap.zero_apply,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
  exact eq_zero_of_piWeak_piColour e.1 e.2

theorem piF_eq_zero {a : AFinite} (h : piF a = 0) : a = 0 :=
  bimodLCCM_eq_zero (eq_zero_of_dc (fun p => bimodLCCM_csmul a Complex.I p) fun u v => congrFun (congrFun h v) u)

/-- ★ `π_F` is injective. -/
theorem piF_injective : Function.Injective piF := fun a b h => by
  have : piFL (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (piF_eq_zero this)

theorem psi_apply (M : Matrix (Fin N) (Fin N) AFinite) (a b c d : Fin N) (f g : Fin 32) :
    psi N M ((a, b), f) ((c, d), g) = if b = d then piF (M a c) f g else 0 := by
  show (∑ i, ∑ j, pM (single i j 1) (M i j)) ((a, b), f) ((c, d), g) = _
  simp only [Matrix.sum_apply, pM, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · simp [hbd, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hbd]

/-- ★ `ψ` is injective. -/
theorem psi_injective : Function.Injective (psi N) := by
  intro M M' h
  have h0 : psi N (M - M') = 0 := by rw [map_sub, h, sub_self]
  refine Matrix.ext fun a c => ?_
  have hz : (M - M') a c = 0 := piF_eq_zero (by
    ext f g
    have := congrFun (congrFun h0 ((a, a), f)) ((c, a), g)
    rw [psi_apply, if_pos rfl] at this
    simpa using this)
  rwa [Matrix.sub_apply, sub_eq_zero] at hz

/-- `ψ(M*) = ψ(M)*` (entrywise `π_F(b*) = π_F(b)*`, `piF_star`). -/
theorem psi_conjTranspose (M : Matrix (Fin N) (Fin N) AFinite) : psi N Mᴴ = (psi N M)ᴴ := by
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [conjTranspose_apply, psi_apply, psi_apply, conjTranspose_apply, piF_star]
  by_cases hbd : b = d
  · subst hbd; simp [conjTranspose_apply]
  · simp [hbd, Ne.symm hbd]

/-- The anti-Hermitian part of the real carrier. -/
noncomputable def skewReal (N : ℕ) : Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  realAlg N ⊓ skewSub _

theorem psi_mem_skew {M : Matrix (Fin N) (Fin N) AFinite} (hM : M ∈ skewSub (Matrix (Fin N) (Fin N) AFinite)) :
    psi N M ∈ skewSub (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) := by
  rw [mem_skewSub] at hM ⊢
  rw [star_eq_conjTranspose] at hM ⊢
  rw [← psi_conjTranspose, hM, map_neg]

/-- `ψ` identifies the skew matrices over `A_F` with the anti-Hermitian part of the real carrier. -/
noncomputable def skewRealEquiv (N : ℕ) : skewSub (Matrix (Fin N) (Fin N) AFinite) ≃ₗ[ℝ] skewReal N :=
  LinearEquiv.ofBijective
    (((psi N).comp (skewSub _).subtype).codRestrict (skewReal N) fun M => ⟨⟨M.1, rfl⟩, psi_mem_skew M.2⟩)
    ⟨fun M M' h => Subtype.ext (psi_injective (congrArg Subtype.val h)), fun X => by
      obtain ⟨⟨M, hM⟩, hX⟩ := X.2
      refine ⟨⟨M, ?_⟩, Subtype.ext hM⟩
      rw [mem_skewSub, star_eq_conjTranspose]
      apply psi_injective
      rw [psi_conjTranspose, map_neg, hM, ← star_eq_conjTranspose]
      exact (mem_skewSub _).1 hX⟩

/-- ★★ **The anti-Hermitian real carrier has dimension `12N² + N`** (`u(N) ⊕ sp(N) ⊕ u(3N)`). -/
theorem finrank_skewReal (N : ℕ) : finrank ℝ (skewReal N) = 12 * N * N + N := by
  rw [← (skewRealEquiv N).finrank_eq]; exact finrank_skew_matrix_AF N

/-! ## §4  The unimodular cut `Tr_{H_F} A = 0` removes `N²` -/

theorem dc_bimodL_diag (a : AFinite) (k : Fin 32) : dc (bimodLCCM a) k k = (lmat a k) (cRow k) (cRow k) := by
  show ccoef k (bimodLCCM a (cu k)) = _
  rw [bimodL_cu, ccoef_sum]
  simp only [ccoef_csmul, ccoef_cu]
  rw [Finset.sum_eq_single (cRow k)]
  · rw [cIdx_cRow_cCol, if_pos rfl, mul_one]
  · intro m _ hm
    rw [if_neg (fun e => hm (by rw [← e, cRow_cIdx])), mul_zero]
  · simp

/-- The unit index as (copy, row, column). -/
def cEquiv : Fin 2 × Fin 4 × Fin 4 ≃ Fin 32 where
  toFun p := cIdx p.1 p.2.1 p.2.2
  invFun k := (cpy k, cRow k, cCol k)
  left_inv p := by simp [cRow_cIdx, cCol_cIdx]
  right_inv k := cIdx_cRow_cCol k

/-- `Tr π_F(a) = 4 Tr π_weak(a) + 4 Tr π_colour(a)`. -/
theorem trace_piF (a : AFinite) : trace (piF a) = 4 * trace (piWeak a) + 4 * trace (piColour a) := by
  have h : trace (piF a) = ∑ k, (lmat a k) (cRow k) (cRow k) := by
    simp only [Matrix.trace, Matrix.diag, piF, fmat, dc_bimodL_diag]
  rw [h, ← Equiv.sum_comp cEquiv]
  simp only [cEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two, cRow_cIdx, lmat,
    if_pos (cIdx_zero_lt _ _), if_neg (cIdx_one_not_lt _ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]
  push_cast; ring

/-- `(0, 0, c·1_3) ∈ A_F` has `Tr π_F = 12 c`. -/
theorem trace_piF_colourScalar (c : ℂ) : trace (piF ((0, 0, c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite)) = 12 * c := by
  rw [trace_piF, piWeak_apply, piColour_apply]
  simp [Matrix.trace, Fin.sum_univ_four, weakMat, colourMat, Matrix.one_apply]
  ring

/-- The partial trace over `H_F`. -/
noncomputable def trF (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →ₗ[ℝ] Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ where
  toFun X p q := ∑ f, X (p, f) (q, f)
  map_add' X Y := by ext; simp [Finset.sum_add_distrib]
  map_smul' r X := by ext; simp [Finset.smul_sum]

/-- `b ↦ Tr π_F(b)`. -/
noncomputable def traceT : AFinite →ₗ[ℝ] ℂ := (Matrix.traceLinearMap (Fin 32) ℝ ℂ).comp piFL

/-- The section `z ↦ (0, 0, (z/12)·1₃)` of `traceT`. -/
noncomputable def secT : ℂ →ₗ[ℝ] AFinite where
  toFun z := (0, 0, (z / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  map_add' z w := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    show ((z + w) / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = (z / 12) • 1 + (w / 12) • 1
    rw [add_div, add_smul]
  map_smul' r z := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    show ((r • z) / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = r • ((z / 12) • 1)
    rw [← smul_assoc, Complex.real_smul, Complex.real_smul, mul_div_assoc]

theorem traceT_star (b : AFinite) : traceT (star b) = star (traceT b) := by
  show trace (piF (star b)) = star (trace (piF b))
  rw [piF_star, trace_conjTranspose]

theorem secT_star (z : ℂ) : secT (star z) = star (secT z) := by
  show ((0, 0, (star z / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite) = star (0, 0, (z / 12) • 1)
  refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
  show (star z / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ) = star ((z / 12) • 1)
  rw [star_smul, star_one, star_div₀]; simp

theorem traceT_secT (z : ℂ) : traceT (secT z) = z := by
  show trace (piF ((0, 0, (z / 12) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite)) = z
  rw [trace_piF_colourScalar]; ring

/-- `τ(M)_ij = Tr π_F(M_ij)`. -/
noncomputable def tau (N : ℕ) : Matrix (Fin N) (Fin N) AFinite →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ := traceT.mapMatrix

theorem trF_psi (M : Matrix (Fin N) (Fin N) AFinite) :
    trF N (psi N M) = tau N M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  show ∑ f, psi N M ((a, b), f) ((c, d), f) = trace (piF (M a c)) * (1 : Matrix (Fin N) (Fin N) ℂ) b d
  simp only [psi_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · simp [hbd, Matrix.trace, Matrix.diag]
  · simp [hbd]

theorem trF_psi_eq_zero_iff (M : Matrix (Fin N) (Fin N) AFinite) : trF N (psi N M) = 0 ↔ tau N M = 0 := by
  rw [trF_psi]
  constructor
  · intro h; ext i j
    have := congrFun (congrFun h (i, i)) (j, i)
    simpa [kroneckerMap_apply] using this
  · intro h; rw [h, zero_kronecker]

/-- Skew matrices over `A_F` whose `τ` vanishes. -/
noncomputable def Ktau (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) AFinite) :=
  skewSub (Matrix (Fin N) (Fin N) AFinite) ⊓ LinearMap.ker (tau N)

/-- `dim Ktau = 11N² + N`, from `SkewDim.finrank_skew_ker_add` and `finrank_skew_matrix_AF`. The `have`s bridge the
`Module ℝ ℂ` instance path (`RangeDimension.lean`'s note): the statements are defeq, `rw` would refuse. -/
theorem finrank_Ktau (N : ℕ) : finrank ℝ (Ktau N) = 11 * N * N + N := by
  haveI : FiniteDimensional ℝ AFinite := finiteDimensional_AF
  have h1 : finrank ℝ (Ktau N) + N * N = finrank ℝ (skewSub (Matrix (Fin N) (Fin N) AFinite)) :=
    finrank_skew_ker_add traceT secT traceT_star secT_star traceT_secT N
  have h2 : finrank ℝ (skewSub (Matrix (Fin N) (Fin N) AFinite)) = 12 * N * N + N := finrank_skew_matrix_AF N
  linarith

/-- The unimodular anti-Hermitian real carrier: `Tr_{H_F} A = 0`. -/
noncomputable def skewRealU (N : ℕ) : Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  skewReal N ⊓ LinearMap.ker (trF N)

theorem skewRealU_eq_map : skewRealU N = (Ktau N).map (psi N) := by
  ext X; constructor
  · rintro ⟨⟨⟨M, rfl⟩, hX⟩, hK⟩
    obtain ⟨⟨M', hM'⟩, he⟩ := (skewRealEquiv N).surjective ⟨psi N M, ⟨⟨M, rfl⟩, hX⟩⟩
    have hMM : M' = M := psi_injective (congrArg Subtype.val he)
    subst hMM
    exact ⟨M', ⟨hM', (trF_psi_eq_zero_iff M').1 hK⟩, rfl⟩
  · rintro ⟨M, ⟨hM, hK⟩, rfl⟩
    exact ⟨⟨⟨M, rfl⟩, psi_mem_skew hM⟩, (trF_psi_eq_zero_iff M).2 hK⟩

/-- ★★ **The unimodular cut**: `dim = 11N² + N`, i.e. `Tr_{H_F} A = 0` removes `N²` (`13 → 12` at `N = 1`). -/
theorem finrank_skewRealU (N : ℕ) : finrank ℝ (skewRealU N) = 11 * N * N + N := by
  rw [skewRealU_eq_map, ← (Submodule.equivMapOfInjective _ psi_injective _).finrank_eq, finrank_Ktau]


/-! ## §5  No `J`-kernel: the cut is physical -/

theorem jc_sum {ι σ : Type*} [Fintype ι] [DecidableEq ι] (X : RealEvenData ι) (s : Finset σ)
    (f : σ → Matrix ι ι ℂ) : X.jc (∑ i ∈ s, f i) = ∑ i ∈ s, X.jc (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RealEvenData.jc_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, X.jc_add, ih]

theorem jF_psi_apply (M : Matrix (Fin N) (Fin N) AFinite) (a b c d : Fin N) (f g : Fin 32) :
    (fiberMF N).jF (psi N M) ((a, b), f) ((c, d), g) = if a = c then piFo (star (M b d)) f g else 0 := by
  have hs : (fiberMF N).jF (psi N M) = ∑ i, ∑ j, pMo (single i j 1)ᴴ (star (M i j)) := by
    show (fiberMF N).toData.jc (∑ i, ∑ j, pM (single i j 1) (M i j)) = _
    rw [jc_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [jc_sum]
    exact Finset.sum_congr rfl fun j _ => fiber_jF_pM _ _
  rw [hs]
  simp only [Matrix.sum_apply, pMo, kroneckerMap_apply, transpose_apply, conjTranspose_apply, Matrix.single_apply,
    Matrix.one_apply]
  by_cases hac : a = c
  · subst hac
    simp only [← ite_and]
    rw [Finset.sum_eq_single b (fun x _ hx => Finset.sum_eq_zero fun y _ => by
        rw [if_neg (fun h : x = b ∧ y = d => hx h.1)]; simp) (by simp),
      Finset.sum_eq_single d (fun y _ hy => by rw [if_neg (fun h : b = b ∧ y = d => hy h.2)]; simp) (by simp)]
    simp
  · simp [hac]

theorem fmat_neg (S : HFGen →ₗ[ℝ] HFGen) : fmat (-S) = -fmat S := by
  ext v u; simp only [fmat, dc, LinearMap.neg_apply, ccoef_neg, Matrix.neg_apply]

theorem piFo_neg (m : AFinite) : piFo (-m) = -piFo m := by
  rw [piFo, piFo, ← fmat_neg]; congr 1
  exact LinearMap.ext fun x => by simp [bimodRCCM, prodEnd_apply, R_op, map_neg, Matrix.mul_neg]

/-- An anti-Hermitian `m ∈ A_F` that acts the same on the left and on the right is zero: the left and right images
meet only in real scalars `(c, c, c·1₃)`, and those are Hermitian. -/
theorem eq_zero_of_piF_eq_piFo {m : AFinite} (h : piF m = piFo m) (hs : star m = -m) : m = 0 := by
  have hC : IsCLinearGen (bimodLCCM m - bimodRCCM m) := fun p => by
    simp only [LinearMap.sub_apply, bimodLCCM_csmul, bimodRCCM_csmul, smul_sub]
  have hLR : bimodLCCM m = bimodRCCM m := by
    refine sub_eq_zero.mp (eq_zero_of_dc hC fun u v => ?_)
    have := congrFun (congrFun h v) u
    simp only [piF, piFo, fmat] at this
    rw [dc_sub, this, sub_self]
  have hx : ∀ x : HFBlock, piWeak m * x = x * piColour m := fun x => by
    have := congrArg Prod.fst (LinearMap.congr_fun hLR (x, 0))
    simpa [bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op] using this
  have hWC : piWeak m = piColour m := by simpa using hx 1
  obtain ⟨c, hc⟩ : piWeak m ∈ Set.range (Matrix.scalar (Fin 4)) :=
    mem_range_scalar_of_commute_single fun i j _ => by
      show single i j 1 * piWeak m = piWeak m * single i j 1
      rw [hx, hWC]
  have h22 : m.1 = c := by
    have := congrFun (congrFun hc 2) 2
    rw [piWeak_apply] at this; simpa [weakMat, Matrix.scalar_apply] using this.symm
  have h33 : star m.1 = c := by
    have := congrFun (congrFun hc 3) 3
    rw [piWeak_apply] at this; simpa [weakMat, Matrix.scalar_apply] using this.symm
  have hl : star m.1 = -m.1 := congrArg Prod.fst hs
  have hc0 : c = 0 := by
    have : c = -c := by
      calc c = star m.1 := h33.symm
        _ = -m.1 := hl
        _ = -c := by rw [h22]
    have h2 : (2 : ℂ) * c = 0 := by linear_combination this
    simpa using h2
  have hW : piWeak m = 0 := by rw [← hc, hc0, map_zero]
  exact eq_zero_of_piWeak_piColour hW (hWC ▸ hW)

/-- `A ↦ A + JAJ⁻¹` on the fiber, as a real-linear map. -/
noncomputable def physMap (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →ₗ[ℝ]
      Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun X := X + (fiberMF N).jF X
  map_add' X Y := by simp only [Fiber.jF, RealEvenData.jc_add]; abel
  map_smul' r X := by
    simp only [Fiber.jF, RingHom.id_apply]
    rw [show r • X = (r : ℂ) • X from (Complex.coe_smul r X).symm, RealEvenData.jc_smul, Complex.star_def,
      Complex.conj_ofReal, smul_add, Complex.coe_smul, Complex.coe_smul]
    rfl

/-- ★★ **No `J`-kernel in the real form.** `A + JAJ⁻¹ = 0` with `A` anti-Hermitian in the real carrier forces
`A = 0`. (In the complex model `A = i·1` is a kernel element.) -/
theorem phys_injective {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hX : X ∈ skewReal N)
    (h0 : physMap N X = 0) : X = 0 := by
  obtain ⟨⟨M, hM⟩, he⟩ := (skewRealEquiv N).surjective ⟨X, hX⟩
  have hXM : psi N M = X := congrArg Subtype.val he
  subst hXM
  have hMs : star M = -M := (mem_skewSub _).1 hM
  have entry : ∀ a c f g, psi N M ((a, a), f) ((c, a), g) + (fiberMF N).jF (psi N M) ((a, a), f) ((c, a), g) = 0 :=
    fun a c f g => by have := congrFun (congrFun h0 ((a, a), f)) ((c, a), g); simpa [physMap] using this
  have hMz : M = 0 := by
    refine Matrix.ext fun a c => ?_
    by_cases hac : a = c
    · subst hac
      have hd : star (M a a) = -M a a := by
        have := congrFun (congrFun hMs a) a; simpa [Matrix.star_apply] using this
      refine eq_zero_of_piF_eq_piFo ?_ hd
      ext f g
      have := entry a a f g
      rw [psi_apply, jF_psi_apply, if_pos rfl, if_pos rfl, hd, piFo_neg, Matrix.neg_apply] at this
      linear_combination this
    · refine piF_eq_zero (Matrix.ext fun f g => ?_)
      have := entry a c f g
      rw [psi_apply, jF_psi_apply, if_pos rfl, if_neg hac, add_zero] at this
      simpa using this
  rw [hMz, map_zero]

/-- ★★★ **The physical dimensions of the real form**: `12N² + N` without and `11N² + N` with the unimodular
condition. The cut of `N²` is genuine (no `J`-kernel absorbs it). -/
theorem finrank_phys_skewReal (N : ℕ) : finrank ℝ ((skewReal N).map (physMap N)) = 12 * N * N + N := by
  have hinj : Function.Injective ((physMap N).domRestrict (skewReal N)) := fun X Y h => by
    have : physMap N (X.1 - Y.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg id h)
    exact Subtype.ext (sub_eq_zero.mp (phys_injective (Submodule.sub_mem _ X.2 Y.2) this))
  rw [← LinearMap.range_domRestrict, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_skewReal]

theorem finrank_phys_skewRealU (N : ℕ) : finrank ℝ ((skewRealU N).map (physMap N)) = 11 * N * N + N := by
  have hinj : Function.Injective ((physMap N).domRestrict (skewRealU N)) := fun X Y h => by
    have : physMap N (X.1 - Y.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg id h)
    exact Subtype.ext (sub_eq_zero.mp (phys_injective (Submodule.sub_mem _ X.2.1 Y.2.1) this))
  rw [← LinearMap.range_domRestrict, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_skewRealU]

end CCM.Fuzzy
