import CCM.Fuzzy.ComplexCarrier

/-!
# The complex model's physical gauge dimension `15N² − 1` and the format-2 convention (CLAIMS: measured → proved)

`physMap N A = A + JAJ⁻¹` (`RealForm.lean`). In the real form it is injective on the anti-Hermitian carrier
(`phys_injective`). In the complex model it has a one-dimensional kernel, `ℝ · i1`.

* §1 `jF_apply`: `J X J⁻¹` is entrywise `conj(X((b, a), Jx f)((d, c), Jx g))` (the fiber's `U = Tm ⊗ U_F` is the
  permutation `((a, b), f) ↦ ((b, a), Jx f)`).
* §2 `fibre_Jodd`: an element `w` of `span_ℂ π_F(A_F)` with `w + J_F w J_F⁻¹ = 0` is `i t · 1`. `Jx` swaps the two
  copies and transposes row and column; on `blk(wM α β Q, colourMat α m)` that forces `β = α`, `Q = α·1`, `m = α·1`
  and `α = −ᾱ`.
* §3 `phys_kernel`: `A + JAJ⁻¹ = 0` with `A` anti-Hermitian in the carrier forces `A = i t · 1`. ★
  `finrank_phys_skewFiber`: the physical dimension is `15N² − 1` for `N ≥ 1` (measured 14 at N = 1 and 59 at N = 2).
* §4 the format-2 convention. `physMap_pM_one`: for anti-Hermitian `L`, `L ⊗ 1 + J(L ⊗ 1)J⁻¹ = ad(L) ⊗ 1`.
  ★ `format2_convention`: the physical space equals `{A + JAJ⁻¹ : Tr_{H_F} A = 0} + ad(u(N)) ⊗ 1`
  ("unimodular `A` plus a separate `L`" = "unrestricted `A` with `L = 0`"). `format2_disjoint`: the two summands meet
  only in 0. `finrank_phys_skewFiberU` = `14N²` and `finrank_adSub` = `N² − 1` (measured 56 + 3 at N = 2,
  126 + 8 at N = 3).
-/

open Matrix Compatibility.NCG Module
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  `J X J⁻¹` entrywise -/

/-- The fiber's `J` permutes the basis: `((a, b), f) ↦ ((b, a), Jx f)`. -/
def piJ (x : (Fin N × Fin N) × Fin 32) : (Fin N × Fin N) × Fin 32 := ((x.1.2, x.1.1), Jx x.2)

theorem U_entry (x w : (Fin N × Fin N) × Fin 32) : (Tm N ⊗ₖ UF) x w = if w = piJ x then 1 else 0 := by
  obtain ⟨⟨a, b⟩, f⟩ := x
  obtain ⟨⟨c, d⟩, g⟩ := w
  simp only [kroneckerMap_apply, Tm, UF, piJ, Prod.mk.injEq]
  by_cases h1 : a = d ∧ b = c <;> by_cases h2 : g = Jx f
  · rw [if_pos h1, if_pos h2, if_pos ⟨⟨h1.2.symm, h1.1.symm⟩, h2⟩, mul_one]
  · rw [if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1.2.symm, h.1.1.symm⟩)]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 ⟨h.1.2.symm, h.1.1.symm⟩)]

theorem U_mul_apply (C : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (x z : (Fin N × Fin N) × Fin 32) : ((Tm N ⊗ₖ UF) * C) x z = C (piJ x) z := by
  rw [Matrix.mul_apply]
  simp only [U_entry, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (piJ x), if_pos (Finset.mem_univ _)]

theorem mul_Uh_apply (C : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (z y : (Fin N × Fin N) × Fin 32) : (C * (Tm N ⊗ₖ UF)ᴴ) z y = C z (piJ y) := by
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, U_entry]
  have : ∀ w, C z w * star (if w = piJ y then (1 : ℂ) else 0) = if w = piJ y then C z w else 0 := fun w => by
    split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_eq' Finset.univ (piJ y), if_pos (Finset.mem_univ _)]

/-- ★ `J X J⁻¹` on the fiber, entrywise. -/
theorem jF_apply (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (a b c d : Fin N)
    (f g : Fin 32) :
    (fiberMF N).jF X ((a, b), f) ((c, d), g) = star (X ((b, a), Jx f) ((d, c), Jx g)) := by
  show ((Tm N ⊗ₖ UF) * conjM X * (Tm N ⊗ₖ UF)ᴴ) ((a, b), f) ((c, d), g) = _
  rw [mul_Uh_apply, U_mul_apply]
  rfl

/-! ## §2  The `J`-odd part of the fibre -/

theorem Jx_cIdx0 (i j : Fin 4) : Jx (cIdx 0 i j) = cIdx 1 j i := by
  rw [Jx, if_pos (cIdx_zero_lt i j), cCol_cIdx, cRow_cIdx]

theorem blk_cIdx0 (X Y : HFBlock) (i j k l : Fin 4) :
    blk X Y (cIdx 0 i j) (cIdx 0 k l) = if j = l then X i k else 0 := by
  simp only [blk, cpy_cIdx, cCol_cIdx, cRow_cIdx, true_and, if_pos (cIdx_zero_lt i j)]

theorem blk_cIdx1 (X Y : HFBlock) (i j k l : Fin 4) :
    blk X Y (cIdx 1 i j) (cIdx 1 k l) = if j = l then Y i k else 0 := by
  simp only [blk, cpy_cIdx, cCol_cIdx, cRow_cIdx, true_and, if_neg (cIdx_one_not_lt i j)]

theorem blk_smul_one (α : ℂ) : blk (α • 1) (α • 1) = α • (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
  ext f g
  simp only [blk, ite_self, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : cpy f = cpy g ∧ cCol f = cCol g
  · rw [if_pos h]
    by_cases hr : cRow f = cRow g
    · rw [if_pos hr, if_pos]
      rw [← cIdx_cRow_cCol f, ← cIdx_cRow_cCol g, h.1, h.2, hr]
    · rw [if_neg hr, if_neg]
      intro e; exact hr (e ▸ rfl)
  · rw [if_neg h, if_neg (fun (e : f = g) => h ⟨e ▸ rfl, e ▸ rfl⟩), mul_zero]

/-- ★ **The `J`-odd elements of the fibre are `i t · 1`.** `Jx` swaps the copies and transposes, so on
`blk(wM α β Q, colourMat α m)` the relation reads `[j = l] X i k + conj([i = k] Y j l) = 0`: both blocks are scalar,
`β = α`, `Q = α·1`, `m = α·1` and `α = −ᾱ`. -/
theorem fibre_Jodd {w : Matrix (Fin 32) (Fin 32) ℂ} (hw : w ∈ piFSpan)
    (h : ∀ f g, w f g + star (w (Jx f) (Jx g)) = 0) : ∃ t : ℝ, w = ((t : ℂ) * Complex.I) • 1 := by
  rw [piFSpan_eq_range] at hw
  obtain ⟨⟨α, β, Q, m⟩, rfl⟩ := hw
  simp only [LinearMap.coe_comp, Function.comp_apply, pairL_apply, blkL_apply] at h ⊢
  have e : ∀ i j k l : Fin 4,
      (if j = l then wM α β Q i k else 0) + star (if i = k then colourMat α m j l else 0) = 0 := by
    intro i j k l
    have := h (cIdx 0 i j) (cIdx 0 k l)
    rwa [Jx_cIdx0, Jx_cIdx0, blk_cIdx0, blk_cIdx1] at this
  have hα : α + starRingEnd ℂ α = 0 := by simpa [wM, colourMat] using e 2 0 2 0
  have hβ : β = α := by
    have := e 3 0 3 0; simp [wM, colourMat] at this; linear_combination this - hα
  have hQ : Q = α • 1 := by
    ext i k
    fin_cases i <;> fin_cases k
    · have := e 0 0 0 0; simp [wM, colourMat] at this; simp; linear_combination this - hα
    · have := e 0 0 1 0; simpa [wM, colourMat] using this
    · have := e 1 0 0 0; simpa [wM, colourMat] using this
    · have := e 1 0 1 0; simp [wM, colourMat] at this; simp; linear_combination this - hα
  have hQ00 : Q 0 0 = α := by rw [hQ]; simp
  have hm : m = α • 1 := by
    ext j l
    fin_cases j <;> fin_cases l
    · have := congrArg (starRingEnd ℂ) (e 0 1 0 1); simp [wM, colourMat, hQ00] at this; simp
      linear_combination this - hα
    · have := e 0 1 0 2; simpa [wM, colourMat] using this
    · have := e 0 1 0 3; simpa [wM, colourMat] using this
    · have := e 0 2 0 1; simpa [wM, colourMat] using this
    · have := congrArg (starRingEnd ℂ) (e 0 2 0 2); simp [wM, colourMat, hQ00] at this; simp
      linear_combination this - hα
    · have := e 0 2 0 3; simpa [wM, colourMat] using this
    · have := e 0 3 0 1; simpa [wM, colourMat] using this
    · have := e 0 3 0 2; simpa [wM, colourMat] using this
    · have := congrArg (starRingEnd ℂ) (e 0 3 0 3); simp [wM, colourMat, hQ00] at this; simp
      linear_combination this - hα
  have hW : wM α α (α • 1) = α • 1 := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [wM]
  have hC : colourMat α (α • 1) = α • 1 := by
    ext i k; fin_cases i <;> fin_cases k <;> simp [colourMat]
  have hre : α.re = 0 := by
    have := congrArg Complex.re hα; simp at this; linarith
  refine ⟨α.im, ?_⟩
  have hαI : α = (α.im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  rw [hβ, hQ, hm, hW, hC, blk_smul_one, ← hαI]

/-! ## §3  The `J`-kernel on the carrier and the physical dimension -/

theorem physMap_apply_entry (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (a b c d : Fin N) (f g : Fin 32) :
    physMap N X ((a, b), f) ((c, d), g) = X ((a, b), f) ((c, d), g) + star (X ((b, a), Jx f) ((d, c), Jx g)) := by
  show (X + (fiberMF N).jF X) ((a, b), f) ((c, d), g) = _
  rw [Matrix.add_apply, jF_apply]

/-- ★ **The `J`-kernel of the complex carrier is `ℝ · i1`.** `A + JAJ⁻¹ = 0` with `A` in the carrier forces
`A = i t · 1`: the off-diagonal blocks vanish, all diagonal blocks are equal, and the common block is `J`-odd in the
fibre (`fibre_Jodd`). Anti-Hermiticity is not needed. -/
theorem phys_kernel {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hX : X ∈ fiberAlg N)
    (h0 : physMap N X = 0) : ∃ t : ℝ, X = ((t : ℂ) * Complex.I) • 1 := by
  rcases isEmpty_or_nonempty (Fin N) with hE | ⟨⟨a₀⟩⟩
  · exact ⟨0, Matrix.ext fun x _ => (IsEmpty.false x.1.1).elim⟩
  rw [fiberAlg_eq_range] at hX
  obtain ⟨M, rfl⟩ := hX
  have entry : ∀ a b c d f g, psiW N M ((a, b), f) ((c, d), g) +
      star (psiW N M ((b, a), Jx f) ((d, c), Jx g)) = 0 := fun a b c d f g => by
    have := congrFun (congrFun h0 ((a, b), f)) ((c, d), g)
    rwa [physMap_apply_entry, Matrix.zero_apply] at this
  have hoff : ∀ a c, a ≠ c → M a c = 0 := fun a c hac => by
    refine Subtype.ext (Matrix.ext fun f g => ?_)
    have := entry a a c a f g
    rw [psiW_apply, psiW_apply, if_pos rfl, if_neg hac, star_zero, add_zero] at this
    simpa using this
  have hdiag : ∀ a b f g, (M a a : Matrix (Fin 32) (Fin 32) ℂ) f g +
      star ((M b b : Matrix (Fin 32) (Fin 32) ℂ) (Jx f) (Jx g)) = 0 := fun a b f g => by
    have := entry a b a b f g
    rwa [psiW_apply, psiW_apply, if_pos rfl, if_pos rfl] at this
  have heq : ∀ a, M a a = M a₀ a₀ := fun a => by
    refine Subtype.ext (Matrix.ext fun f g => ?_)
    have h1 := hdiag a a₀ f g
    have h2 := hdiag a₀ a₀ f g
    linear_combination h1 - h2
  obtain ⟨t, ht⟩ := fibre_Jodd (M a₀ a₀).2 (hdiag a₀ a₀)
  refine ⟨t, ?_⟩
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [psiW_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hac : a = c
  · subst hac
    rw [heq, ht]
    by_cases hbd : b = d
    · subst hbd; simp [Matrix.one_apply]
    · simp [hbd]
  · rw [hoff a c hac]
    simp [hac]

theorem I_one_mem_skewFiber :
    Complex.I • (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) ∈ skewFiber N := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · show Complex.I • (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) ∈ fiberAlg N
    exact Submodule.smul_mem _ _ (by rw [← pM_one_one]; exact pM_mem _ _)
  · rw [mem_skewSub, Matrix.star_eq_conjTranspose, conjTranspose_I_smul, conjTranspose_one]

theorem physMap_I_one :
    physMap N (Complex.I • (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)) = 0 := by
  show Complex.I • 1 + (fiberMF N).jF (Complex.I • 1) = 0
  rw [Fiber.jF, RealEvenData.jc_smul, RealEvenData.jc_one, Complex.star_def, Complex.conj_I, neg_smul,
    add_neg_cancel]

/-- ★★ **The complex model's physical gauge dimension is `15N² − 1`** (measured 14 at N = 1, 59 at N = 2). The
image of the anti-Hermitian carrier under `A ↦ A + JAJ⁻¹` loses exactly the `J`-kernel `ℝ · i1`. -/
theorem finrank_phys_skewFiber (hN : 0 < N) :
    finrank ℝ ((skewFiber N).map (physMap N)) = 15 * N * N - 1 := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  let e : skewFiber N := ⟨Complex.I • 1, I_one_mem_skewFiber⟩
  have he : e ≠ 0 := by
    intro h
    have := congrFun (congrFun (congrArg Subtype.val h) ((⟨0, hN⟩, ⟨0, hN⟩), 0)) ((⟨0, hN⟩, ⟨0, hN⟩), 0)
    simp [e] at this
  have hker : LinearMap.ker ((physMap N).domRestrict (skewFiber N)) = ℝ ∙ e := by
    ext ⟨X, hX⟩
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
    constructor
    · intro h0
      obtain ⟨t, ht⟩ := phys_kernel (Submodule.mem_inf.mp hX).1 h0
      refine ⟨t, Subtype.ext ?_⟩
      show t • (Complex.I • 1) = X
      rw [ht, SemigroupAction.mul_smul]
      exact (Complex.coe_smul t _).symm
    · rintro ⟨t, ht⟩
      have hv : X = t • (Complex.I • 1) := (congrArg Subtype.val ht).symm
      subst hv
      show physMap N (t • (Complex.I • 1)) = 0
      rw [map_smul, physMap_I_one, smul_zero]
  have t := LinearMap.finrank_range_add_finrank_ker ((physMap N).domRestrict (skewFiber N))
  rw [hker, finrank_span_singleton he, finrank_skewFiber, LinearMap.range_domRestrict] at t
  omega

/-! ## §4  The format-2 convention: unimodular `A` plus a separate `L` -/

/-- `L ↦ ad(L) ⊗ 1_F`, real-linear. -/
noncomputable def adK (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun L := adL L ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ)
  map_add' L L' := by ext; simp [adL, kroneckerMap_apply]; ring
  map_smul' r L := by ext; simp [adL, kroneckerMap_apply]; ring

theorem adK_apply (L : Matrix (Fin N) (Fin N) ℂ) (a b c d : Fin N) (f g : Fin 32) :
    adK N L ((a, b), f) ((c, d), g) =
      (L a c * (if b = d then 1 else 0) - (if a = c then 1 else 0) * L d b) * (if f = g then 1 else 0) := by
  show (adL L ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ)) ((a, b), f) ((c, d), g) = _
  simp only [adL, kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, transpose_apply]

theorem pM_one_apply (L : Matrix (Fin N) (Fin N) ℂ) (a b c d : Fin N) (f g : Fin 32) :
    pM L 1 ((a, b), f) ((c, d), g) = L a c * (if b = d then 1 else 0) * (if f = g then 1 else 0) := by
  simp only [pM, piF_one, kroneckerMap_apply, Matrix.one_apply]

theorem trF_entry (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (p q : Fin N × Fin N) :
    trF N X p q = ∑ f, X (p, f) (q, f) := rfl

theorem Jx_eq_Jx {f g : Fin 32} : Jx f = Jx g ↔ f = g :=
  ⟨fun h => by rw [← Jx_Jx f, h, Jx_Jx], fun h => h ▸ rfl⟩

theorem pM_one_mem_skewFiber {L : Matrix (Fin N) (Fin N) ℂ} (hL : Lᴴ = -L) : pM L 1 ∈ skewFiber N := by
  refine Submodule.mem_inf.mpr ⟨pM_mem L 1, ?_⟩
  rw [mem_skewSub]
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  have hc : (starRingEnd ℂ) (L c a) = -L a c := by
    have := congrFun (congrFun hL a) c; simpa [conjTranspose_apply] using this
  rw [Matrix.star_apply, Matrix.neg_apply, pM_one_apply, pM_one_apply]
  by_cases hbd : b = d <;> by_cases hfg : f = g
  · subst hbd; subst hfg; simp [hc]
  · simp [hfg, Ne.symm hfg]
  · simp [hbd, Ne.symm hbd]
  · simp [hbd, Ne.symm hbd]

/-- ★ For anti-Hermitian `L`: `L ⊗ 1 + J(L ⊗ 1)J⁻¹ = ad(L) ⊗ 1`. -/
theorem physMap_pM_one {L : Matrix (Fin N) (Fin N) ℂ} (hL : Lᴴ = -L) : physMap N (pM L 1) = adK N L := by
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  have hc : ∀ x y, (starRingEnd ℂ) (L x y) = -L y x := fun x y => by
    have := congrFun (congrFun hL y) x; simpa [conjTranspose_apply] using this
  rw [physMap_apply_entry, pM_one_apply, pM_one_apply, adK_apply]
  simp only [Jx_eq_Jx]
  by_cases hfg : f = g <;> by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hfg, hac, hbd, hc, ← sub_eq_add_neg]

theorem trFC_pM_one (L : Matrix (Fin N) (Fin N) ℂ) :
    trFC N (pM L 1) = (32 : ℂ) • (L ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  show ∑ f, pM L 1 ((a, b), f) ((c, d), f) = _
  simp only [pM_one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- ★★★ **The format-2 convention (CLAIMS row 67).** The physical space of the complex model,
`{A + JAJ⁻¹ : A anti-Hermitian in the carrier}` ("unrestricted `A`, `L = 0`"), equals
`{A + JAJ⁻¹ : Tr_{H_F} A = 0} + {ad(L) ⊗ 1 : L ∈ u(N)}` ("unimodular `A` plus a separate `L`"). The `M_N ⊗ 1_F`
component `L = Tr_{H_F} A / 32` of `A` is moved into `L`. -/
theorem format2_convention :
    (skewFiber N).map (physMap N) =
      (skewFiberU N).map (physMap N) ⊔ (skewSub (Matrix (Fin N) (Fin N) ℂ)).map (adK N) := by
  apply le_antisymm
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨hAF, hAs⟩ := Submodule.mem_inf.mp hA
    have hAF' : A ∈ fiberAlg N := hAF
    rw [fiberAlg_eq_range] at hAF'
    obtain ⟨M, hM⟩ := hAF'
    set τ := traceW N M with hτdef
    set L : Matrix (Fin N) (Fin N) ℂ := (32 : ℂ)⁻¹ • τ with hLdef
    have htr : trFC N A = τ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by rw [← hM, trFC_psiW]
    have hτ : τᴴ = -τ := by
      have h1 := congrArg (trFC N) ((mem_skewSub _).mp hAs)
      rw [Matrix.star_eq_conjTranspose, trFC_conjTranspose, map_neg, htr] at h1
      ext a c
      have := congrFun (congrFun h1 (a, a)) (c, a)
      simpa [kroneckerMap_apply, conjTranspose_apply] using this
    have hL : Lᴴ = -L := by
      rw [hLdef, conjTranspose_smul, hτ, smul_neg]
      congr 2
      simp
    have hA0 : A - pM L 1 ∈ skewFiberU N := by
      refine Submodule.mem_inf.mpr ⟨Submodule.sub_mem _ hA (pM_one_mem_skewFiber hL), ?_⟩
      rw [LinearMap.mem_ker, ← trFC_apply, map_sub, htr, trFC_pM_one, hLdef, smul_kronecker, smul_smul]
      norm_num
    have hsplit : physMap N A = physMap N (A - pM L 1) + adK N L := by
      rw [map_sub, physMap_pM_one hL, sub_add_cancel]
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨_, hA0, rfl⟩ ⟨L, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_skewSub, Matrix.star_eq_conjTranspose, hL]
  · refine sup_le (Submodule.map_mono inf_le_left) ?_
    rintro _ ⟨L, hL, rfl⟩
    have hL' : Lᴴ = -L := by rw [← Matrix.star_eq_conjTranspose]; exact (mem_skewSub _).mp hL
    exact ⟨pM L 1, pM_one_mem_skewFiber hL', physMap_pM_one hL'⟩

/-- ★★ **No overlap**: the two summands meet only in 0. If `A + JAJ⁻¹ = ad(L) ⊗ 1` with `Tr_{H_F} A = 0`, then
`A − L ⊗ 1` is in the `J`-kernel, so `L` is scalar and `ad(L) = 0`. -/
theorem format2_disjoint :
    Disjoint ((skewFiberU N).map (physMap N)) ((skewSub (Matrix (Fin N) (Fin N) ℂ)).map (adK N)) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨A, hA, rfl⟩ ⟨L, hL, hx⟩
  have hL' : Lᴴ = -L := by rw [← Matrix.star_eq_conjTranspose]; exact (mem_skewSub _).mp hL
  obtain ⟨hAs, hAtr⟩ := Submodule.mem_inf.mp hA
  have hAF : A ∈ fiberAlg N := (Submodule.mem_inf.mp hAs).1
  have h0 : physMap N (A - pM L 1) = 0 := by rw [map_sub, physMap_pM_one hL', hx, sub_self]
  obtain ⟨t, ht⟩ := phys_kernel (Submodule.sub_mem _ hAF (pM_mem L 1)) h0
  have hA' : A = ((t : ℂ) * Complex.I) • 1 + pM L 1 := sub_eq_iff_eq_add.mp ht
  have hLs : ∀ a c, L a c = -((t : ℂ) * Complex.I * (if a = c then 1 else 0)) := by
    intro a c
    have hk : trF N A = 0 := LinearMap.mem_ker.mp hAtr
    have htr := congrFun (congrFun hk (a, a)) (c, a)
    rw [trF_entry, hA'] at htr
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pM_one_apply, Prod.mk.injEq, and_true,
      smul_eq_mul, Finset.sum_add_distrib, Matrix.zero_apply] at htr
    by_cases hac : a = c
    · subst hac
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
      rw [if_pos rfl]; push_cast at htr; linear_combination htr / 32
    · simp only [hac, if_false, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
      rw [if_neg hac]; push_cast at htr; linear_combination htr / 32
  rw [← hx]
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [adK_apply, hLs, hLs, Matrix.zero_apply]
  by_cases hac : a = c <;> by_cases hbd : b = d
  · subst hac; subst hbd; simp
  · simp [hbd, Ne.symm hbd]
  · simp [hac]
  · simp [hac, hbd, Ne.symm hbd]

theorem physMap_inj_skewFiberU {A : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hA : A ∈ skewFiberU N) (h0 : physMap N A = 0) : A = 0 := by
  obtain ⟨hAs, hAtr⟩ := Submodule.mem_inf.mp hA
  obtain ⟨t, ht⟩ := phys_kernel (Submodule.mem_inf.mp hAs).1 h0
  subst ht
  ext ⟨⟨a, b⟩, f⟩ y
  have hk : trF N (((t : ℂ) * Complex.I) • (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ))
    = 0 := LinearMap.mem_ker.mp hAtr
  have htr := congrFun (congrFun hk (a, b)) (a, b)
  rw [trF_entry] at htr
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.zero_apply] at htr
  have ht0 : (t : ℂ) = 0 := by
    have : (32 : ℂ) * Complex.I * (t : ℂ) = 0 := by push_cast at htr; linear_combination htr
    simpa [Complex.I_ne_zero] using this
  simp [ht0]

/-- ★★ The unimodular summand has real dimension `14N²` (`A ↦ A + JAJ⁻¹` is injective there; measured 56 at N = 2,
126 at N = 3). -/
theorem finrank_phys_skewFiberU (N : ℕ) : finrank ℝ ((skewFiberU N).map (physMap N)) = 14 * N * N := by
  have hinj : Function.Injective ((physMap N).domRestrict (skewFiberU N)) := fun X Y h => by
    have : physMap N (X.1 - Y.1) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (congrArg id h)
    exact Subtype.ext (sub_eq_zero.mp (physMap_inj_skewFiberU (Submodule.sub_mem _ X.2 Y.2) this))
  rw [← LinearMap.range_domRestrict, ← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrank_skewFiberU]

theorem adK_kernel {L : Matrix (Fin N) (Fin N) ℂ} (hL : Lᴴ = -L) (h0 : adK N L = 0) :
    ∃ t : ℝ, L = ((t : ℂ) * Complex.I) • 1 := by
  rcases isEmpty_or_nonempty (Fin N) with hE | ⟨⟨a₀⟩⟩
  · exact ⟨0, Matrix.ext fun x _ => (IsEmpty.false x).elim⟩
  have e : ∀ a b c d, L a c * (if b = d then 1 else 0) - (if a = c then 1 else 0) * L d b = 0 :=
    fun a b c d => by
      have := congrFun (congrFun h0 ((a, b), 0)) ((c, d), 0)
      rwa [adK_apply, if_pos rfl, mul_one, Matrix.zero_apply] at this
  have hoff : ∀ a c, a ≠ c → L a c = 0 := fun a c hac => by simpa [hac] using e a a c a
  have hdiag : ∀ a, L a a = L a₀ a₀ := fun a => by simpa [sub_eq_zero] using e a a₀ a a₀
  have hs : (starRingEnd ℂ) (L a₀ a₀) = -L a₀ a₀ := by
    have := congrFun (congrFun hL a₀) a₀; simpa [conjTranspose_apply] using this
  have hre : (L a₀ a₀).re = 0 := by
    have := congrArg Complex.re hs; simp at this; linarith
  refine ⟨(L a₀ a₀).im, ?_⟩
  have hsI : L a₀ a₀ = ((L a₀ a₀).im : ℂ) * Complex.I := Complex.ext (by simp [hre]) (by simp)
  ext a c
  by_cases hac : a = c
  · subst hac; rw [hdiag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← hsI]
  · rw [hoff a c hac, Matrix.smul_apply, Matrix.one_apply_ne hac, smul_zero]

/-- ★★ The `ad` summand has real dimension `N² − 1` (`ad(u(N)) = ad(su(N))`; measured 3 at N = 2, 8 at N = 3). -/
theorem finrank_adSub (hN : 0 < N) :
    finrank ℝ ((skewSub (Matrix (Fin N) (Fin N) ℂ)).map (adK N)) = N * N - 1 := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  have hmem : Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ) ∈ skewSub (Matrix (Fin N) (Fin N) ℂ) := by
    rw [mem_skewSub, Matrix.star_eq_conjTranspose, conjTranspose_I_smul, conjTranspose_one]
  let e : skewSub (Matrix (Fin N) (Fin N) ℂ) := ⟨Complex.I • 1, hmem⟩
  have he : e ≠ 0 := by
    intro h
    have := congrFun (congrFun (congrArg Subtype.val h) ⟨0, hN⟩) ⟨0, hN⟩
    simp [e] at this
  have hker : LinearMap.ker ((adK N).domRestrict (skewSub (Matrix (Fin N) (Fin N) ℂ))) = ℝ ∙ e := by
    ext ⟨L, hL⟩
    have hL' : Lᴴ = -L := by rw [← Matrix.star_eq_conjTranspose]; exact (mem_skewSub _).mp hL
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_span_singleton]
    constructor
    · intro h0
      obtain ⟨t, ht⟩ := adK_kernel hL' h0
      refine ⟨t, Subtype.ext ?_⟩
      show t • (Complex.I • 1) = L
      rw [ht, SemigroupAction.mul_smul]
      exact (Complex.coe_smul t _).symm
    · rintro ⟨t, ht⟩
      have hv : L = t • (Complex.I • 1) := (congrArg Subtype.val ht).symm
      subst hv
      show adK N (t • (Complex.I • 1)) = 0
      rw [map_smul]
      have : adK N (Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) = 0 := by
        ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
        rw [adK_apply, Matrix.zero_apply]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hac : a = c <;> by_cases hbd : b = d
        · subst hac; subst hbd; simp
        · simp [hbd, Ne.symm hbd]
        · simp [hac]
        · simp [hac, hbd, Ne.symm hbd]
      rw [this, smul_zero]
  have t := LinearMap.finrank_range_add_finrank_ker ((adK N).domRestrict (skewSub (Matrix (Fin N) (Fin N) ℂ)))
  rw [hker, finrank_span_singleton he, LinearMap.range_domRestrict] at t
  erw [finrank_skew_matrix_complex] at t
  omega

end CCM.Fuzzy
