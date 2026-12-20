import CCM.Fuzzy.RealForm

/-!
# The complex model's gauge carrier `u(N) ⊕ u(N) ⊕ u(2N) ⊕ u(3N)` (CLAIMS: carrier, measured → proved)

The complex model `M_N(ℂ) ⊗ A_F` has gauge carrier `fiberAlg N = span_ℂ {L(m) ⊗ π_F(a)}` (`Gauge.lean`). Its
anti-Hermitian part was measured at real dimension 15 (N = 1) and 60 (N = 2). This file proves `15N²` for every N.

* §1 `piF_apply'`: `π_F(a)` is `X ⊗ 1` on each copy (`X = π_weak(a)` on copy 0, `π_colour(a)` on copy 1).
  `finrank_piFSpan`: the complex span of `π_F(A_F)` has dimension 15. Over ℂ the scalar `λ` and its conjugate `λ̄`
  separate (1 + 1), the quaternions span `M₂(ℂ)` (4), and `M₃(ℂ)` is already complex (9).
* §2 `finrank_fiberAlg`: `fiberAlg N ≅ M_N(span_ℂ π_F(A_F))`, so `dim_ℂ = 15N²`.
* §3 `finrank_skew_of_star_closed`: for a star-closed complex space of matrices, the anti-Hermitian part has real
  dimension equal to the complex dimension (the Hermitian part is `i` times it).
  ★ `finrank_skewFiber`: the anti-Hermitian part of `fiberAlg N` has real dimension `15N²`.
-/

open Matrix Compatibility.NCG Module
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  The complex span of `π_F(A_F)` -/

/-- `π_F(a)` on the unit basis: `X ⊗ 1` on each copy, `X = lmat a`. -/
theorem piF_apply' (a : AFinite) (f g : Fin 32) :
    piF a f g = if cpy f = cpy g ∧ cCol f = cCol g then (lmat a g) (cRow f) (cRow g) else 0 := by
  show ccoef f (bimodLCCM a (cu g)) = _
  rw [bimodL_cu, ccoef_sum]
  simp only [ccoef_csmul, ccoef_cu]
  by_cases h : cpy f = cpy g ∧ cCol f = cCol g
  · rw [if_pos h, Finset.sum_eq_single (cRow f)]
    · rw [if_pos, mul_one]
      rw [← h.1, ← h.2, cIdx_cRow_cCol]
    · intro m _ hm
      rw [if_neg, mul_zero]
      intro e
      apply hm
      rw [← e, cRow_cIdx]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro m _
    rw [if_neg, mul_zero]
    intro e
    apply h
    rw [← e]
    exact ⟨cpy_cIdx _ _ _, cCol_cIdx _ _ _⟩

theorem lt16_iff_of_cpy {f g : Fin 32} (h : cpy f = cpy g) : f.val < 16 ↔ g.val < 16 := by
  by_cases hf : f.val < 16 <;> by_cases hg : g.val < 16
  · exact iff_of_true hf hg
  · exfalso; simp [cpy, hf, hg] at h
  · exfalso; simp [cpy, hf, hg] at h
  · exact iff_of_false hf hg

/-- The block matrix with `X` on copy 0 and `Y` on copy 1, acting on the row index. -/
noncomputable def blk (X Y : HFBlock) : Matrix (Fin 32) (Fin 32) ℂ := fun f g =>
  if cpy f = cpy g ∧ cCol f = cCol g then (if f.val < 16 then X else Y) (cRow f) (cRow g) else 0

theorem piF_eq_blk (a : AFinite) : piF a = blk (piWeak a) (piColour a) := by
  ext f g
  rw [piF_apply', blk]
  by_cases h : cpy f = cpy g ∧ cCol f = cCol g
  · rw [if_pos h, if_pos h, lmat]
    by_cases hf : f.val < 16
    · rw [if_pos hf, if_pos ((lt16_iff_of_cpy h.1).1 hf)]
    · rw [if_neg hf, if_neg (fun hg => hf ((lt16_iff_of_cpy h.1).2 hg))]
  · rw [if_neg h, if_neg h]

/-- `blk` as a complex-linear map. -/
noncomputable def blkL : HFBlock × HFBlock →ₗ[ℂ] Matrix (Fin 32) (Fin 32) ℂ where
  toFun p := blk p.1 p.2
  map_add' p q := by
    ext f g
    simp only [blk, Matrix.add_apply, Prod.fst_add, Prod.snd_add]
    split_ifs <;> simp
  map_smul' c p := by
    ext f g
    simp only [blk, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem blkL_apply (p : HFBlock × HFBlock) : blkL p = blk p.1 p.2 := rfl

theorem blkL_injective : Function.Injective blkL := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : ∀ c : Fin 2, ∀ i j : Fin 4, blk p.1 p.2 (cIdx c i 0) (cIdx c j 0) = 0 := fun c i j => by
    rw [← blkL_apply, hp]; rfl
  refine Prod.ext ?_ ?_
  · ext i j
    have := h0 0 i j
    rw [blk, if_pos ⟨by simp, by simp [cCol_cIdx]⟩, if_pos (cIdx_zero_lt _ _), cRow_cIdx, cRow_cIdx] at this
    simpa using this
  · ext i j
    have := h0 1 i j
    rw [blk, if_pos ⟨by simp, by simp [cCol_cIdx]⟩, if_neg (cIdx_one_not_lt _ _), cRow_cIdx, cRow_cIdx] at this
    simpa using this

/-- The weak block with independent entries `α, β` on the right-handed rows (over ℂ, `λ` and `λ̄` separate). -/
def wM (α β : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : HFBlock :=
  !![Q 0 0, Q 0 1, 0, 0;
     Q 1 0, Q 1 1, 0, 0;
     0,     0,     α, 0;
     0,     0,     0, β]

/-- The fibre's complex parameters `(α, β, Q, m) ↦ (wM α β Q, colourMat α m)`. -/
noncomputable def pairL :
    ℂ × ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] HFBlock × HFBlock where
  toFun x := (wM x.1 x.2.1 x.2.2.1, colourMat x.1 x.2.2.2)
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [wM, colourMat]
  map_smul' c x := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [wM, colourMat]

theorem pairL_apply (x : ℂ × ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 3) (Fin 3) ℂ) :
    pairL x = (wM x.1 x.2.1 x.2.2.1, colourMat x.1 x.2.2.2) := rfl

theorem pairL_injective : Function.Injective pairL := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨α, β, Q, m⟩ hx
  rw [pairL_apply, Prod.mk_eq_zero] at hx
  obtain ⟨h1, h2⟩ := hx
  have e1 := fun i j => congrFun (congrFun h1 i) j
  have e2 := fun i j => congrFun (congrFun h2 i) j
  have hα : α = 0 := by simpa [wM] using e1 2 2
  have hβ : β = 0 := by simpa [wM] using e1 3 3
  have hQ : Q = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [wM] using e1 0 0
    · simpa [wM] using e1 0 1
    · simpa [wM] using e1 1 0
    · simpa [wM] using e1 1 1
  have hm : m = 0 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [colourMat] using e2 1 1
    · simpa [colourMat] using e2 1 2
    · simpa [colourMat] using e2 1 3
    · simpa [colourMat] using e2 2 1
    · simpa [colourMat] using e2 2 2
    · simpa [colourMat] using e2 2 3
    · simpa [colourMat] using e2 3 1
    · simpa [colourMat] using e2 3 2
    · simpa [colourMat] using e2 3 3
  simp [hα, hβ, hQ, hm]

/-- The complex span of `π_F(A_F)`. -/
noncomputable def piFSpan : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ) := Submodule.span ℂ (Set.range piF)

theorem weakMat_eq_wM (l : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : weakMat l Q = wM l (star l) Q := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem piF_eq_blkL_pairL (a : AFinite) : piF a = blkL (pairL (a.1, star a.1, quatM2 a.2.1, a.2.2)) := by
  rw [piF_eq_blk, blkL_apply, pairL_apply, piWeak_apply, piColour_apply, weakMat_eq_wM]

theorem mem_piFSpan (a : AFinite) : piF a ∈ piFSpan := Submodule.subset_span ⟨a, rfl⟩

/-- The quaternion images span `M₂(ℂ)` over ℂ. -/
theorem M2_decomp (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    Q = ((Q 0 0 + Q 1 1) / 2) • quatM2 ⟨1, 0, 0, 0⟩ + ((Q 0 0 - Q 1 1) / (2 * Complex.I)) • quatM2 ⟨0, 1, 0, 0⟩
      + ((Q 0 1 - Q 1 0) / 2) • quatM2 ⟨0, 0, 1, 0⟩ + ((Q 0 1 + Q 1 0) / (2 * Complex.I)) • quatM2 ⟨0, 0, 0, 1⟩ := by
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatM2_apply, qI, qJ, qK, Matrix.algebraMap_eq_diagonal] <;> field_simp <;> ring_nf

theorem piFSpan_eq_range : piFSpan = LinearMap.range (blkL ∘ₗ pairL) := by
  apply le_antisymm
  · rw [piFSpan, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (piF_eq_blkL_pairL a).symm⟩
  · rintro _ ⟨⟨α, β, Q, m⟩, rfl⟩
    have hsplit : (α, β, Q, m) = α • ((1 : ℂ), (0 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 3) (Fin 3) ℂ))
        + β • ((0 : ℂ), (1 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 3) (Fin 3) ℂ))
        + ((0 : ℂ), (0 : ℂ), Q, (0 : Matrix (Fin 3) (Fin 3) ℂ)) + ((0 : ℂ), (0 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), m) := by
      simp
    have e0 : ∀ c : ℂ, piF ((c, 0, 0) : AFinite)
        = blkL (pairL (c, star c, (0 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 3) (Fin 3) ℂ))) := fun c => by
      rw [piF_eq_blkL_pairL]; simp
    have v1 : blkL (pairL ((1 : ℂ), (0 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 3) (Fin 3) ℂ)))
        = (1 / 2 : ℂ) • (piF ((1, 0, 0) : AFinite) - Complex.I • piF ((Complex.I, 0, 0) : AFinite)) := by
      rw [e0, e0, ← map_smul, ← map_smul, ← map_sub, ← map_sub, ← map_smul, ← map_smul]
      congr 2
      simp
      ring_nf
    have v2 : blkL (pairL ((0 : ℂ), (1 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 3) (Fin 3) ℂ)))
        = (1 / 2 : ℂ) • (piF ((1, 0, 0) : AFinite) + Complex.I • piF ((Complex.I, 0, 0) : AFinite)) := by
      rw [e0, e0, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_smul, ← map_smul]
      congr 2
      simp
      ring_nf
    have vQ : ∀ q : Quaternion ℝ, blkL (pairL ((0 : ℂ), (0 : ℂ), quatM2 q, (0 : Matrix (Fin 3) (Fin 3) ℂ)))
        = piF ((0, q, 0) : AFinite) := fun q => by
      rw [piF_eq_blkL_pairL]; simp
    have vm : blkL (pairL ((0 : ℂ), (0 : ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ), m)) = piF ((0, 0, m) : AFinite) := by
      rw [piF_eq_blkL_pairL]; simp
    have hQ : ((0 : ℂ), (0 : ℂ), Q, (0 : Matrix (Fin 3) (Fin 3) ℂ))
        = ((Q 0 0 + Q 1 1) / 2) • ((0 : ℂ), (0 : ℂ), quatM2 ⟨1, 0, 0, 0⟩, (0 : Matrix (Fin 3) (Fin 3) ℂ))
          + ((Q 0 0 - Q 1 1) / (2 * Complex.I)) • ((0 : ℂ), (0 : ℂ), quatM2 ⟨0, 1, 0, 0⟩, (0 : Matrix (Fin 3) (Fin 3) ℂ))
          + ((Q 0 1 - Q 1 0) / 2) • ((0 : ℂ), (0 : ℂ), quatM2 ⟨0, 0, 1, 0⟩, (0 : Matrix (Fin 3) (Fin 3) ℂ))
          + ((Q 0 1 + Q 1 0) / (2 * Complex.I)) • ((0 : ℂ), (0 : ℂ), quatM2 ⟨0, 0, 0, 1⟩, (0 : Matrix (Fin 3) (Fin 3) ℂ)) := by
      simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      rw [← M2_decomp Q]
    show blkL (pairL (α, β, Q, m)) ∈ piFSpan
    rw [hsplit, hQ]
    simp only [map_add, map_smul, v1, v2, vm, vQ]
    repeat' first
      | exact mem_piFSpan _
      | apply Submodule.add_mem
      | apply Submodule.sub_mem
      | apply Submodule.smul_mem

/-- ★ **The complex span of `π_F(A_F)` has dimension 15** (`ℂ ⊕ ℂ ⊕ M₂(ℂ) ⊕ M₃(ℂ)`). -/
theorem finrank_piFSpan : finrank ℂ piFSpan = 15 := by
  have hinj : Function.Injective (blkL ∘ₗ pairL) := by
    rw [LinearMap.coe_comp]; exact blkL_injective.comp pairL_injective
  rw [piFSpan_eq_range, LinearMap.finrank_range_of_inj hinj]
  simp [Module.finrank_prod, Module.finrank_matrix]


/-! ## §2  `fiberAlg N ≅ M_N(span_ℂ π_F(A_F))` -/

variable {N : ℕ}

/-- `((a, b), f), ((c, d), g) ↦ δ_bd · M_ac(f, g)`, i.e. `Σ_ac (E_ac ⊗ 1) ⊗ M_ac`. -/
noncomputable def psiW (N : ℕ) :
    Matrix (Fin N) (Fin N) piFSpan →ₗ[ℂ] Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun M := fun x y => if x.1.2 = y.1.2 then ((M x.1.1 y.1.1 : piFSpan) : Matrix (Fin 32) (Fin 32) ℂ) x.2 y.2 else 0
  map_add' M M' := by
    ext x y
    simp only [Matrix.add_apply, Submodule.coe_add]
    split_ifs <;> simp
  map_smul' c M := by
    ext x y
    simp only [Matrix.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    split_ifs <;> simp

theorem psiW_apply (M : Matrix (Fin N) (Fin N) piFSpan) (a b c d : Fin N) (f g : Fin 32) :
    psiW N M ((a, b), f) ((c, d), g) = if b = d then ((M a c : piFSpan) : Matrix (Fin 32) (Fin 32) ℂ) f g else 0 :=
  rfl

theorem psiW_injective : Function.Injective (psiW N) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  ext a c f g
  have := congrFun (congrFun hM ((a, a), f)) ((c, a), g)
  rw [psiW_apply, if_pos rfl] at this
  simpa using this

theorem kron_mem_fiberAlg (m : Matrix (Fin N) (Fin N) ℂ) {w : Matrix (Fin 32) (Fin 32) ℂ} (hw : w ∈ piFSpan) :
    (m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ w ∈ fiberAlg N := by
  induction hw using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨a, rfl⟩ := hx'
    exact pM_mem m a
  | zero => rw [kronecker_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [kronecker_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [kronecker_smul]; exact Submodule.smul_mem _ _ hx

theorem fiberAlg_eq_range : fiberAlg N = LinearMap.range (psiW N) := by
  apply le_antisymm
  · rw [fiberAlg, Submodule.span_le]
    rintro _ ⟨⟨m, a⟩, rfl⟩
    refine ⟨fun i j => m i j • ⟨piF a, mem_piFSpan a⟩, ?_⟩
    ext ⟨⟨i, b⟩, f⟩ ⟨⟨j, d⟩, g⟩
    rw [psiW_apply]
    simp only [pM, kroneckerMap_apply, Matrix.one_apply, Submodule.coe_smul, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · rintro _ ⟨M, rfl⟩
    have hsum : psiW N M = ∑ i, ∑ j,
        (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ ((M i j : piFSpan) : Matrix (Fin 32) (Fin 32) ℂ) := by
      ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
      rw [psiW_apply]
      simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hbd : b = d
      · simp [hbd, ite_and, Finset.sum_ite_eq']
      · simp [hbd]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => kron_mem_fiberAlg _ (M i j).2

/-- ★ **`dim_ℂ fiberAlg N = 15 N²`.** -/
theorem finrank_fiberAlg (N : ℕ) : finrank ℂ (fiberAlg N) = 15 * N * N := by
  rw [fiberAlg_eq_range, LinearMap.finrank_range_of_inj psiW_injective]
  show finrank ℂ (Fin N → Fin N → piFSpan) = _
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, finrank_piFSpan]
  ring

/-! ## §3  The anti-Hermitian part of a star-closed complex space -/

theorem conjTranspose_I_smul {ι : Type*} (x : Matrix ι ι ℂ) : (Complex.I • x)ᴴ = -(Complex.I • xᴴ) := by
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul]

/-- For a star-closed complex space `V` of matrices, `(s, t) ↦ s − i t` is an ℝ-linear bijection from two copies of
its anti-Hermitian part onto `V`. Hence the anti-Hermitian part has real dimension `dim_ℂ V`. -/
theorem finrank_skew_of_star_closed {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Submodule ℂ (Matrix ι ι ℂ))
    (hV : ∀ x ∈ V, xᴴ ∈ V) :
    finrank ℝ ↥((V.restrictScalars ℝ) ⊓ skewSub (Matrix ι ι ℂ)) = finrank ℂ V := by
  set S := (V.restrictScalars ℝ) ⊓ skewSub (Matrix ι ι ℂ) with hS
  have memV : ∀ p : S, (p : Matrix ι ι ℂ) ∈ V := fun p => (Submodule.mem_inf.1 p.2).1
  have skew : ∀ p : S, (p : Matrix ι ι ℂ)ᴴ = -(p : Matrix ι ι ℂ) := fun p => by
    have := (mem_skewSub _).1 (Submodule.mem_inf.1 p.2).2
    rwa [star_eq_conjTranspose] at this
  let g : (S × S) →ₗ[ℝ] V :=
    { toFun := fun p => ⟨(p.1 : Matrix ι ι ℂ) - Complex.I • (p.2 : Matrix ι ι ℂ),
        V.sub_mem (memV p.1) (V.smul_mem _ (memV p.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, smul_add]
        abel
      map_smul' := fun r p => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Submodule.coe_smul_of_tower,
          RingHom.id_apply, smul_sub]
        rw [smul_comm r Complex.I] }
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨s, t⟩ h
    have h0 : (s : Matrix ι ι ℂ) - Complex.I • (t : Matrix ι ι ℂ) = 0 := congrArg Subtype.val h
    have h1 := congrArg conjTranspose h0
    rw [conjTranspose_sub, skew s, conjTranspose_I_smul, skew t, conjTranspose_zero] at h1
    have hs : (s : Matrix ι ι ℂ) = 0 := by
      have : (2 : ℂ) • (s : Matrix ι ι ℂ) = 0 := by
        rw [two_smul]
        have e : (s : Matrix ι ι ℂ) + s = ((s : Matrix ι ι ℂ) - Complex.I • (t : Matrix ι ι ℂ))
            - (-(s : Matrix ι ι ℂ) - -(Complex.I • -(t : Matrix ι ι ℂ))) := by
          simp only [smul_neg]; abel
        rw [e, h0, h1, sub_zero]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have ht : (t : Matrix ι ι ℂ) = 0 := by
      rw [hs, zero_sub, neg_eq_zero] at h0
      exact (smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero
    exact Prod.ext (Subtype.ext hs) (Subtype.ext ht)
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hxV⟩
    have hs : (1 / 2 : ℝ) • (x - xᴴ) ∈ S := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · exact (V.restrictScalars ℝ).smul_mem _ (V.sub_mem hxV (hV x hxV))
      · rw [mem_skewSub, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_sub,
          conjTranspose_conjTranspose, star_trivial, ← smul_neg, neg_sub]
    have ht : (1 / 2 : ℝ) • (Complex.I • (x + xᴴ)) ∈ S := by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · exact (V.restrictScalars ℝ).smul_mem _ (V.smul_mem _ (V.add_mem hxV (hV x hxV)))
      · rw [mem_skewSub, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_I_smul, conjTranspose_add,
          conjTranspose_conjTranspose, star_trivial, add_comm (xᴴ) x, smul_neg]
    refine ⟨(⟨_, hs⟩, ⟨_, ht⟩), Subtype.ext ?_⟩
    show (1 / 2 : ℝ) • (x - xᴴ) - Complex.I • ((1 / 2 : ℝ) • (Complex.I • (x + xᴴ))) = x
    rw [smul_comm Complex.I ((1 / 2 : ℝ)), smul_smul, Complex.I_mul_I]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  haveI : Module.Finite ℂ (Matrix ι ι ℂ) := inferInstanceAs (Module.Finite ℂ (ι → ι → ℂ))
  -- `Module ℝ ℂ` is shadowed by the Lie-algebra path in this import context (`RangeDimension.lean`, [G])
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  haveI : Module.Finite ℝ (Matrix ι ι ℂ) := Module.Finite.trans ℂ (Matrix ι ι ℂ)
  have e := (LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_prod] at e
  have t := Module.finrank_mul_finrank ℝ ℂ V
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [h2] at t
  omega

/-- The anti-Hermitian part of the complex gauge carrier. -/
noncomputable def skewFiber (N : ℕ) :
    Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  (fiberAlg N).restrictScalars ℝ ⊓ skewSub _

/-- ★★ **The complex model's anti-Hermitian gauge carrier has real dimension `15N²`**
(`u(N) ⊕ u(N) ⊕ u(2N) ⊕ u(3N)`; measured 15 at N = 1 and 60 at N = 2). -/
theorem finrank_skewFiber (N : ℕ) : finrank ℝ (skewFiber N) = 15 * N * N := by
  rw [skewFiber, finrank_skew_of_star_closed _ (fun x hx => fiberAlg_star hx), finrank_fiberAlg]


/-! ## §4  The unimodular cut `Tr_{H_F} A = 0` removes `N²` -/

/-- `Tr_{H_F}`, as a complex-linear map (`trF` is its real-linear version). -/
noncomputable def trFC (N : ℕ) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →ₗ[ℂ]
      Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ where
  toFun X p q := ∑ f, X (p, f) (q, f)
  map_add' X Y := by ext; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext; simp [Finset.mul_sum]

theorem trFC_apply (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    trFC N X = trF N X := rfl

theorem trFC_conjTranspose (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    trFC N Xᴴ = (trFC N X)ᴴ := by
  ext p q
  show ∑ f, Xᴴ (p, f) (q, f) = star (∑ f, X (q, f) (p, f))
  rw [star_sum]
  rfl

/-- The unimodular part of the complex carrier, as a complex space. -/
noncomputable def fiberAlgU (N : ℕ) :
    Submodule ℂ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  fiberAlg N ⊓ LinearMap.ker (trFC N)

theorem fiberAlgU_star {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hX : X ∈ fiberAlgU N) : Xᴴ ∈ fiberAlgU N := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hX
  refine Submodule.mem_inf.2 ⟨fiberAlg_star h1, ?_⟩
  rw [LinearMap.mem_ker] at h2 ⊢
  rw [trFC_conjTranspose, h2, conjTranspose_zero]

/-- The entrywise trace of a `piFSpan`-valued matrix. -/
noncomputable def traceW (N : ℕ) : Matrix (Fin N) (Fin N) piFSpan →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  ((Matrix.traceLinearMap (Fin 32) ℂ ℂ).comp piFSpan.subtype).mapMatrix

theorem traceW_apply (M : Matrix (Fin N) (Fin N) piFSpan) (a c : Fin N) :
    traceW N M a c = trace ((M a c : piFSpan) : Matrix (Fin 32) (Fin 32) ℂ) := rfl

theorem trFC_psiW (M : Matrix (Fin N) (Fin N) piFSpan) :
    trFC N (psiW N M) = traceW N M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  show ∑ f, psiW N M ((a, b), f) ((c, d), f) = traceW N M a c * (1 : Matrix (Fin N) (Fin N) ℂ) b d
  simp only [psiW_apply, traceW_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · simp [hbd, Matrix.trace, Matrix.diag]
  · simp [hbd]

theorem trace_piF_one : trace (piF 1) = 32 := by
  rw [piF_one, Matrix.trace_one]; simp

theorem traceW_surjective : Function.Surjective (traceW N) := by
  intro T
  refine ⟨fun a c => (T a c / 32) • ⟨piF 1, mem_piFSpan 1⟩, ?_⟩
  ext a c
  rw [traceW_apply]
  simp only [Submodule.coe_smul, Matrix.trace_smul, trace_piF_one, smul_eq_mul]
  field_simp

theorem fiberAlgU_eq_map : fiberAlgU N = (LinearMap.ker (traceW N)).map (psiW N) := by
  ext X
  constructor
  · intro hX
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hX
    rw [fiberAlg_eq_range] at h1
    obtain ⟨M, rfl⟩ := h1
    refine ⟨M, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rw [LinearMap.mem_ker, trFC_psiW] at h2
    ext i j
    have := congrFun (congrFun h2 (i, i)) (j, i)
    simpa [kroneckerMap_apply] using this
  · rintro ⟨M, hM, rfl⟩
    refine Submodule.mem_inf.2 ⟨fiberAlg_eq_range ▸ ⟨M, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hM
    rw [LinearMap.mem_ker, trFC_psiW, hM, zero_kronecker]

/-- `dim_ℂ fiberAlgU N = 14 N²`. -/
theorem finrank_fiberAlgU (N : ℕ) : finrank ℂ (fiberAlgU N) = 14 * N * N := by
  rw [fiberAlgU_eq_map, ← (Submodule.equivMapOfInjective _ psiW_injective _).finrank_eq]
  have rn := LinearMap.finrank_range_add_finrank_ker (traceW N)
  rw [LinearMap.range_eq_top_of_surjective _ traceW_surjective, finrank_top, Module.finrank_matrix,
    Module.finrank_self] at rn
  have hdom : finrank ℂ (Matrix (Fin N) (Fin N) piFSpan) = 15 * N * N := by
    show finrank ℂ (Fin N → Fin N → piFSpan) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi_fintype, finrank_piFSpan]
    ring
  rw [hdom] at rn
  simp only [Fintype.card_fin, mul_one] at rn
  linarith

/-- The unimodular anti-Hermitian complex carrier: `Tr_{H_F} A = 0`. -/
noncomputable def skewFiberU (N : ℕ) :
    Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  skewFiber N ⊓ LinearMap.ker (trF N)

theorem skewFiberU_eq : skewFiberU N = (fiberAlgU N).restrictScalars ℝ ⊓ skewSub _ := by
  ext X
  simp only [skewFiberU, skewFiber, fiberAlgU, Submodule.mem_inf, Submodule.restrictScalars_mem,
    LinearMap.mem_ker, trFC_apply]
  tauto

/-- ★★ **The unimodular cut in the complex model**: the anti-Hermitian carrier with `Tr_{H_F} A = 0` has real
dimension `14N²`, a cut of `N²` (measured 14 at N = 1 and 56 at N = 2). -/
theorem finrank_skewFiberU (N : ℕ) : finrank ℝ (skewFiberU N) = 14 * N * N := by
  rw [skewFiberU_eq, finrank_skew_of_star_closed _ (fun x hx => fiberAlgU_star hx), finrank_fiberAlgU]

end CCM.Fuzzy
