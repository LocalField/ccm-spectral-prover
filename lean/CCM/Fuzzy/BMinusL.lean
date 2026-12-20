import CCM.Fuzzy.UnimodularGauge
import CCM.NCG.PatiSalamCut

/-! # B−L: the colour-preserving direction the Mukhanov redesign adds, and its carrier trace

Under Chamseddine–Connes–Mukhanov (`ACC = M₂(ℍ) × M₄(ℂ)`, `PatiSalamCut.lean`), colour sits inside the algebra's
`M₄(ℂ)` with the lepton as a fourth colour. The current embedding puts the lepton on slot 0 and the colours on slots
1–3 (`colourMat`). The condensed direction of the scan, the central colour mode `(0, 0, i·1₃)`, then stops being
central:

    colourMat 0 (i·1₃) = diag(0, i, i, i) = ¾ · i·1₄ + ¼ · i·diag(−3, 1, 1, 1)

**Normalization.** `bMinusL = diag(−3, 1, 1, 1)` is `3 (B − L)`: the physical charge is `B − L = diag(−1, ⅓, ⅓, ⅓)`
(lepton `−1`, quark `⅓`), and `bMinusL` is the `SU(4)` generator `T₁₅` up to scale. So the second term is
`¾ · i·(B − L)` in physical units; every statement below is about `bMinusL`.

**§1, in the algebra's `M₄(ℂ)`** (`colourMat_centralColour_split`):
* the first term is the trace part (`¾` of the squared norm, `frob_shares`);
* the second is along `bMinusL` (`¼` of the squared norm, `frob_shares`). It is traceless (`trace_bMinusL`) and
  commutes with every `colourMat λ m` (`commute_bMinusL_colourMat`), so with colour `SU(3)`;
* the two parts are orthogonal (`trace_scalar_mul_bMinusL`);
* `[VW]` vacuity witness: `i·1₄`, equal lepton and colour phases, has no B−L component (`trace_bMinusL_mul_scalar`),
  while `colourMat 0 (i·1₃)` has one (`trace_bMinusL_mul_colour`).

**§2, the carrier-trace lemma.** The cut the model actually imposes is on the carrier, `Tr_H A_μ = 0` (the 11-01 global
cut, `trace_gauge_invariant`), not on `M₄(ℂ)`. `traceCC a` is the trace of `ACC`'s action on the same `ℂ³²` as
`traceT` (`traceCC_eq`: `4 Tr (m2hMat Q) + 4 Tr m`).
* ★★ `traceCC_bMinusL`: B−L has carrier trace `0`, so the global cut keeps it; `traceCC_scalar`: the trace part has
  `16 i`, so the cut removes it.
* `traceCC_colourMat`: on colour, `ACC` and the current `A_F` have the same carrier trace, `Tr π_CC(0, colourMat 0 m) =
  Tr π_F(0, 0, m)`.
* ★ `traceT_centralColour_split`: the condensed direction's carrier trace lies wholly in the trace part,
  `12 i = ¾ · 16 i + ¼ · 0`; and `trace_psi_centralColour_eq` ties it to the 11-01 fuzzy carrier, `Tr_H = N² · 12 i`.

**§3, ★★ the order-one cut removes it** (12-16 review). `B − L` lives in `ACC`, not in `A_F`
(`bMinusL_not_mem_AF`: `(0, 0, i·bMinusL)` is outside `range embedPS`, because `embedPS` puts `A_F`'s `λ` both on
`ℍ_R` and on the lepton slot). So by `orderOne_selects_AF`, `diracCCM` is not order-one on `A_F ∪ {i·bMinusL}`
(`not_isOrderOnePSOn_bMinusL`). The cut that `PatiSalamCut.lean` uses to carry `ACC` to `A_F` therefore removes this
direction. B−L is "a direction to run" only if the redesign does **not** impose order one with `diracCCM` on all of
`ACC`. That fork is Brody's (Mukhanov note §3): keep the cut (gauge content stays `A_F`'s), drop it (Chamseddine–
Connes–van Suijlekom's inner fluctuations without the first-order condition, `[cited]`, not read here), or change
`D_F`.

`[G]` What this does not say: that the dynamics chooses B−L. The current model's colour-preserving traceless direction
(hypercharge) was not chosen classically under the cut; this is a direction to run, not a fix. Nor is the redesign
built: `ACC`-valued fields on the fuzzy base, and the finite two-sided relation, are owed.
-/

open Matrix Compatibility.NCG

namespace CCM.Fuzzy

/-! ## §1  The split in the algebra's `M₄(ℂ)` -/

/-- `3 (B − L)` on the lepton/colour index, lepton in slot 0 (`colourMat`'s convention); `T₁₅` up to scale. -/
noncomputable def bMinusL : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![-3, 1, 1, 1]

theorem trace_bMinusL : trace bMinusL = 0 := by
  simp [bMinusL, Matrix.trace, Fin.sum_univ_four]
  norm_num

theorem bMinusL_conjTranspose : bMinusLᴴ = bMinusL := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bMinusL, diagonal]

/-- B−L commutes with every `colourMat λ m`, so with colour `SU(3)`. -/
theorem commute_bMinusL_colourMat (lam : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) : Commute bMinusL (colourMat lam m) := by
  show bMinusL * colourMat lam m = colourMat lam m * bMinusL
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bMinusL, colourMat, Matrix.mul_apply, diagonal]
  ring

/-- ★ **The split**: `colourMat 0 (i·1₃) = ¾ · i·1₄ + ¼ · i·bMinusL` (`= ¾ · i·(B − L)` in physical units). -/
theorem colourMat_centralColour_split :
    colourMat 0 (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      (3 / 4 : ℂ) • (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) + (1 / 4 : ℂ) • (Complex.I • bMinusL) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colourMat, bMinusL, diagonal] <;> ring

/-- The two parts are orthogonal for the Frobenius pairing. -/
theorem trace_scalar_mul_bMinusL :
    trace ((Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ * (Complex.I • bMinusL)) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, bMinusL, diagonal]
  ring_nf
  norm_num [Complex.I_sq]

/-- `‖colourMat 0 (i·1₃)‖² = 3` (Frobenius). -/
theorem frob_colour :
    trace ((colourMat 0 (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)))ᴴ *
      colourMat 0 (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))) = 3 := by
  simp [Matrix.trace, Fin.sum_univ_four, colourMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  ring_nf

/-- `‖i·1₄‖² = 4`. -/
theorem frob_scalar : trace ((Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ * (Complex.I • 1)) = 4 := by
  simp [Matrix.trace]

/-- `‖i·(B − L)‖² = 12`. -/
theorem frob_bMinusL : trace ((Complex.I • bMinusL)ᴴ * (Complex.I • bMinusL)) = 12 := by
  rw [Matrix.conjTranspose_smul, bMinusL_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp [bMinusL, Matrix.trace_diagonal, Fin.sum_univ_four, Complex.conj_I]
  norm_num

/-- The norm shares: with the split's coefficients the trace part carries `¾` of `‖colourMat 0 (i·1₃)‖² = 3`
(`(¾)² · 4 = 9/4`) and B−L carries `¼` (`(¼)² · 12 = 3/4`); by orthogonality they add up to `3`. -/
theorem frob_shares :
    (3 / 4 : ℂ) ^ 2 * trace ((Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ * (Complex.I • 1)) = 3 / 4 * 3 ∧
      (1 / 4 : ℂ) ^ 2 * trace ((Complex.I • bMinusL)ᴴ * (Complex.I • bMinusL)) = 1 / 4 * 3 := by
  rw [frob_scalar, frob_bMinusL]
  constructor <;> norm_num

/-- `[VW]` `i·1₄` (equal lepton and colour phases) has no B−L component. -/
theorem trace_bMinusL_mul_scalar : trace (bMinusL * (Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0 := by
  simp [Matrix.trace, Fin.sum_univ_four, bMinusL, diagonal]
  ring

/-- The condensed direction `colourMat 0 (i·1₃)` does have one. -/
theorem trace_bMinusL_mul_colour :
    trace (bMinusL * colourMat 0 (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))) = 3 * Complex.I := by
  simp [Matrix.trace, Fin.sum_univ_four, bMinusL, colourMat, diagonal, Matrix.mul_apply]
  ring

/-! ## §2  The carrier-trace lemma -/

/-- The block `prodEnd (L X) (L Y)` uses on the copy of `k`. -/
noncomputable def lmatXY (X Y : HFBlock) (k : Fin 32) : HFBlock := if k.val < 16 then X else Y

theorem prodL_cu (X Y : HFBlock) (k : Fin 32) :
    prodEnd (L (R := ℝ) X) (L (R := ℝ) Y) (cu k) = ∑ m, (lmatXY X Y k) m (cRow k) • cu (cIdx (cpy k) m (cCol k)) := by
  by_cases hk : k.val < 16
  · have hc : cpy k = 0 := by simp [cpy, hk]
    rw [cu_of_lt hk]
    simp only [hc, cu_cIdx, if_true, lmatXY, if_pos hk, prodEnd_apply, L, LinearMap.mulLeft_apply]
    refine Prod.ext ?_ ?_
    · simp [mul_single_one, Prod.fst_sum, Matrix.smul_single]
    · simp [Prod.snd_sum]
  · have hc : cpy k = 1 := by simp [cpy, hk]
    rw [cu_of_not_lt hk]
    simp only [hc, cu_cIdx, one_ne_zero, if_false, lmatXY, if_neg hk, prodEnd_apply, L, LinearMap.mulLeft_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [mul_single_one, Prod.snd_sum, Matrix.smul_single]

theorem dc_prodL_diag (X Y : HFBlock) (k : Fin 32) :
    dc (prodEnd (L (R := ℝ) X) (L (R := ℝ) Y)) k k = (lmatXY X Y k) (cRow k) (cRow k) := by
  show ccoef k (prodEnd (L (R := ℝ) X) (L (R := ℝ) Y) (cu k)) = _
  rw [prodL_cu, ccoef_sum]
  simp only [ccoef_csmul, ccoef_cu]
  rw [Finset.sum_eq_single (cRow k)]
  · rw [cIdx_cRow_cCol, if_pos rfl, mul_one]
  · intro m _ hm
    rw [if_neg (fun e => hm (by rw [← e, cRow_cIdx])), mul_zero]
  · simp

/-- `Tr fmat(prodEnd (L X) (L Y)) = 4 Tr X + 4 Tr Y`: the carrier trace of a block-left action. -/
theorem trace_fmat_prodL (X Y : HFBlock) :
    trace (fmat (prodEnd (L (R := ℝ) X) (L (R := ℝ) Y))) = 4 * trace X + 4 * trace Y := by
  have h : trace (fmat (prodEnd (L (R := ℝ) X) (L (R := ℝ) Y))) = ∑ k, (lmatXY X Y k) (cRow k) (cRow k) := by
    simp only [Matrix.trace, Matrix.diag, fmat, dc_prodL_diag]
  rw [h, ← Equiv.sum_comp cEquiv]
  simp only [cEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two, cRow_cIdx, lmatXY,
    if_pos (cIdx_zero_lt _ _), if_neg (cIdx_one_not_lt _ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Matrix.trace, Matrix.diag, Finset.mul_sum]
  push_cast; ring

/-- The carrier trace of the Chamseddine–Connes action, on the same `ℂ³²` as `traceT`. -/
noncomputable def traceCC (a : ACC) : ℂ := trace (fmat (bimodLCC a))

theorem traceCC_eq (a : ACC) : traceCC a = 4 * trace (m2hMat a.1) + 4 * trace a.2 :=
  trace_fmat_prodL _ _

theorem m2hMat_zero : m2hMat 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m2hMat, quatM2]

/-- On the algebra's `M₄(ℂ)` the carrier trace is `4 Tr`. -/
theorem traceCC_m4 (m : Matrix (Fin 4) (Fin 4) ℂ) : traceCC ((0, m) : ACC) = 4 * trace m := by
  rw [traceCC_eq]
  simp [m2hMat_zero]

/-- ★★ **The carrier-trace lemma.** B−L has carrier trace `0`: the global cut `Tr_H A = 0` keeps it. -/
theorem traceCC_bMinusL : traceCC ((0, Complex.I • bMinusL) : ACC) = 0 := by
  rw [traceCC_m4, Matrix.trace_smul, trace_bMinusL]
  simp

/-- The trace part has carrier trace `16 i`: the global cut removes it. -/
theorem traceCC_scalar : traceCC ((0, Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) : ACC) = 16 * Complex.I := by
  rw [traceCC_m4, Matrix.trace_smul, Matrix.trace_one]
  simp
  ring

/-- On colour, the redesign and the current model have the same carrier trace. -/
theorem traceCC_colourMat (m : Matrix (Fin 3) (Fin 3) ℂ) :
    traceCC ((0, colourMat 0 m) : ACC) = traceT ((0, 0, m) : AFinite) := by
  rw [traceCC_m4, traceT_colour]
  simp [Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_three, colourMat]

/-- ★ **The condensed direction's carrier trace lies wholly in the trace part**: `12 i = ¾ · 16 i + ¼ · 0`. -/
theorem traceT_centralColour_split :
    traceT ((0, 0, Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite) =
      (3 / 4 : ℂ) * traceCC ((0, Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) : ACC) +
        (1 / 4 : ℂ) * traceCC ((0, Complex.I • bMinusL) : ACC) := by
  rw [traceCC_scalar, traceCC_bMinusL, ← traceCC_colourMat, traceCC_m4]
  simp [Matrix.trace, Fin.sum_univ_four, colourMat]
  ring

/-- On the 11-01 fuzzy carrier: the constant central colour mode has `Tr_H = N² ·` its `ACC` carrier trace. -/
theorem trace_psi_centralColour_eq (N : ℕ) :
    trace (psi N (centralColour N)) =
      (N : ℂ) * N * traceCC ((0, colourMat 0 (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))) : ACC) := by
  rw [trace_psi_centralColour, traceCC_colourMat, traceT_colour]
  simp [Matrix.trace]
  ring

/-! ## §3  The order-one cut removes B−L -/

/-- `B − L` is not in `A_F`: `embedPS` puts `λ` on `ℍ_R` as well as on the lepton slot, so a zero `ℍ_R` part forces
a zero lepton entry, while `i·bMinusL` has `−3i` there. -/
theorem bMinusL_not_mem_AF : ((0, 0, Complex.I • bMinusL) : APS) ∉ Set.range embedPS := by
  rintro ⟨a, ha⟩
  have h1 := congrArg (fun x : APS => x.2.1.re) ha
  have h2 := congrArg (fun x : APS => x.2.1.imI) ha
  have h3 := congrArg (fun x : APS => x.2.2 0 0) ha
  simp [embedPS, colourMat, bMinusL] at h1 h2 h3
  have : a.1 = 0 := Complex.ext h1 h2
  rw [this] at h3
  simp at h3

/-- ★★ **The order-one cut removes B−L**: `diracCCM` is not order-one on `A_F ∪ {i·bMinusL}`. -/
theorem not_isOrderOnePSOn_bMinusL :
    ¬ IsOrderOnePSOn diracCCM (insert ((0, 0, Complex.I • bMinusL) : APS) (Set.range embedPS)) := by
  intro h
  have hS := orderOne_selects_AF _ (Set.subset_insert _ _) h
  exact bMinusL_not_mem_AF (hS ▸ Set.mem_insert _ _)

end CCM.Fuzzy
