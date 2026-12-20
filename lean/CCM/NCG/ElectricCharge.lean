import CCM.NCG.Hypercharge
import CCM.NCG.Stabiliser

/-!
# Electric charge per particle on `F`, one generation

Design: agent-workspace `Formalization/References/gauge_group_electric_charge_design.md` §Q (12-19), built on Brody's
go of 12-19.

**Predictions (written before this file).**
* **Q1.** The generator `X_Q = (i/2, ½·i_ℍ, −(i/6)·1₃)` (the unimodular `U(1)` direction plus `T₃` along the quaternion
  `i`) acts diagonally on all 32 basis entries. The particle entries get `0, 2/3, −1, −1/3` (rows `↑L, ↓L, ↑R, ↓R` at the
  lepton column: `ν, e`; at the colour columns: `u, d`), and antiparticles get the negatives. `Q = T₃ + Y/2` with the
  hypercharges of `Hypercharge.lean`: CCM 2006 Rem 3.10 on the carrier.
* **Q2.** For `Y` with a nonzero Dirac coupling, the `X ∈ 𝔰𝔲(A_F)` with `[ad X, D(Y)] = 0` are exactly `ℝ·X_Q ⊕ 𝔰𝔲(3)`:
  the Dirac Yukawas, which play the Higgs vev, leave the photon and colour unbroken. With the Majorana term alone, every
  direction commutes (Q-W2). Hypercharge alone is broken (Q-W3).

Convention: `adGen X = π(X) − π°(X)`, the derivative of the gauge action `u ↦ π(u) π°(u*)`. Charges are read as
`adGen X_Q · e = (i·Q)·e`.
-/

namespace Compatibility.NCG

open Matrix

/-! ## Q1. The charge table -/

/-- The `T₃` direction: the quaternion `θ·i` (`quatM2 = diag(iθ, −iθ)` on the left-handed rows). -/
noncomputable def t3Gen (θ : ℝ) : AFinite := (0, ⟨0, θ, 0, 0⟩, 0)

/-- The electric-charge generator `u1Gen (c/2) (−c/6) + t3Gen (c/2) = (ic/2, (c/2)·i_ℍ, −(ic/6)·1₃)`. -/
noncomputable def qGen (c : ℝ) : AFinite := u1Gen (c / 2) (-(c / 2) / 3) + t3Gen (c / 2)

/-- Particle entry `(i, j)` (rows `↑L ↓L ↑R ↓R`; columns lepton, colour 1–3). -/
noncomputable def entry (i j : Fin 4) : HFGen := (single i j 1, 0)

/-- The electric charge of particle entry `(i, j)`. -/
noncomputable def elCharge (i j : Fin 4) : ℝ :=
  if i.val % 2 = 0 then (if j = 0 then 0 else 2 / 3) else (if j = 0 then -1 else -1 / 3)

/-- `T₃` on the rows. -/
noncomputable def t3 : Fin 4 → ℝ := ![1 / 2, -1 / 2, 0, 0]

/-- ★ **`Q = T₃ + Y/2`**, a lemma about the hypercharges `hyp` of `Hypercharge.lean`, not a definition. -/
theorem elCharge_eq (i j : Fin 4) : elCharge i j = t3 i + hyp (node i j) / 2 := by
  fin_cases i <;> fin_cases j <;> simp [elCharge, t3, hyp, node] <;> norm_num

theorem quatM2_t3 (θ : ℝ) : quatM2 ⟨0, θ, 0, 0⟩ = (θ : ℂ) • qI := by
  simp [quatM2_apply]
  rfl

theorem piWeak_qGen (c : ℝ) :
    piWeak (qGen c) = diagonal ![(c / 2 : ℂ) * Complex.I, -((c / 2 : ℂ) * Complex.I), (c / 2 : ℂ) * Complex.I,
      -((c / 2 : ℂ) * Complex.I)] := by
  have hq : (qGen c).2.1 = ⟨0, c / 2, 0, 0⟩ := by
    simp [qGen, u1Gen, t3Gen]
  rw [piWeak_apply, hq, quatM2_t3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [qGen, u1Gen, t3Gen, weakMat, qI, Complex.conj_ofReal] <;> ring

theorem piColour_qGen (c : ℝ) :
    piColour (qGen c) = diagonal ![(c / 2 : ℂ) * Complex.I, -((c / 6 : ℂ) * Complex.I), -((c / 6 : ℂ) * Complex.I),
      -((c / 6 : ℂ) * Complex.I)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qGen, u1Gen, t3Gen, colourMat, Matrix.one_apply] <;> ring

/-- The charge matrix `iQ`. -/
noncomputable def qch (c : ℝ) (i j : Fin 4) : ℂ := ((c * elCharge i j : ℝ) : ℂ) * Complex.I

/-- `adGen X_Q` is entrywise: `iQ` on particles, `−iQ` (transposed) on antiparticles. -/
theorem adGen_qGen_apply (c : ℝ) (p : HFGen) :
    adGen (qGen c) p = (Matrix.of fun i j => qch c i j * p.1 i j, Matrix.of fun i j => -(qch c j i) * p.2 i j) := by
  obtain ⟨x, y⟩ := p
  simp only [adGen, LinearMap.sub_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, piWeak_qGen, piColour_qGen]
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.of_apply] <;>
    fin_cases i <;> fin_cases j <;> simp [qch, elCharge] <;> ring

/-- ★ **Q1, the charge table.** -/
theorem adGen_qGen_entry (c : ℝ) (i j : Fin 4) :
    adGen (qGen c) (entry i j) = (((c * elCharge i j : ℝ) : ℂ) * Complex.I) • entry i j := by
  rw [adGen_qGen_apply]
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [entry, qch, single_apply] <;> split_ifs <;> simp_all

/-- ★ Antiparticles carry the opposite charge. -/
theorem adGen_qGen_entryBar (c : ℝ) (i j : Fin 4) :
    adGen (qGen c) (swapJ (entry i j)) = (-(((c * elCharge i j : ℝ) : ℂ) * Complex.I)) • swapJ (entry i j) := by
  rw [adGen_qGen_apply]
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [entry, qch, single_apply, conjTranspose_apply] <;>
    split_ifs <;> simp_all

/-- ★ **Charge is conserved by every `D(Y)`**: each edge joins entries of equal charge. -/
theorem commute_adGen_qGen_diracY (c : ℝ) (Y : Yukawa) :
    adGen (qGen c) * diracY Y = diracY Y * adGen (qGen c) := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  simp only [Module.End.mul_apply, adGen_qGen_apply]
  simp only [diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single, e31_eq_single,
    ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [single_apply, qch, elCharge] <;> ring

/-- `[VW]` **Q-W1.** "Charge per entry" needs the `i`-axis of `ℍ`: the `j`-direction is not diagonal on entries. -/
theorem t3_j_not_diagonal : adGen aJ wNuL = (-1 : ℂ) • wEL := by
  have h0 : bimodRCCM aJ wNuL = 0 := by
    refine Prod.ext ?_ ?_ <;> simp [aJ, bimodRCCM, R_op, wNuL, colourMat_zero]
  simp only [adGen, LinearMap.sub_apply, h0, sub_zero, bimodL_aJ_wNuL]

/-! ## Q2. The unbroken directions: `Q` is derived -/

/-- `𝔰𝔲(A_F)`: anti-Hermitian and traceless on `H_F` (`traceH`, CCM Def 2.13 infinitesimally). -/
def IsSuAF (X : AFinite) : Prop := star X = -X ∧ traceH X = 0

/-- At least one Dirac (non-Majorana) coupling. -/
def HasDirac (Y : Yukawa) : Prop := Y.nu ≠ 0 ∨ Y.e ≠ 0 ∨ Y.u ≠ 0 ∨ Y.d ≠ 0

theorem adGen_add (X X' : AFinite) : adGen (X + X') = adGen X + adGen X' := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [adGen, bimodLCCM, bimodRCCM, L, R_op, weakMat_add, colourMat_add, Matrix.add_mul, Matrix.mul_add] <;> abel

/-- The entries of `adGen X p`. -/
theorem adGen_fst (X : AFinite) (p : HFGen) (i j : Fin 4) :
    (adGen X p).1 i j = ∑ k, piWeak X i k * p.1 k j - ∑ k, p.1 i k * piColour X k j := by
  simp [adGen, bimodLCCM, bimodRCCM, L, R_op, Matrix.mul_apply]

theorem quatM2_entries (q : Quaternion ℝ) :
    quatM2 q 0 0 = q.re + q.imI * Complex.I ∧ quatM2 q 1 0 = -q.imJ + q.imK * Complex.I ∧
    quatM2 q 0 1 = q.imJ + q.imK * Complex.I ∧ quatM2 q 1 1 = q.re - q.imI * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [quatM2_apply, qI, qJ, qK, Matrix.algebraMap_eq_diagonal] <;> ring

/-- Four `D(Y)` entries, read off the single-matrix form. -/
theorem diracY_fst_entries (Y : Yukawa) (p : HFGen) :
    (diracY Y p).1 0 0 = Y.nu * p.1 2 0 ∧ (diracY Y p).1 1 0 = Y.e * p.1 3 0 ∧
    (diracY Y p).1 0 1 = Y.u * p.1 2 1 ∧ (diracY Y p).1 1 1 = Y.d * p.1 3 1 := by
  obtain ⟨x, y⟩ := p
  simp only [diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single, e31_eq_single,
    ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [single_apply]

/-- Decomposition of `𝔰𝔲(A_F)`. -/
theorem isSuAF_parts {X : AFinite} (hX : IsSuAF X) :
    X.1.re = 0 ∧ X.2.1.re = 0 ∧ star X.2.2 = -X.2.2 ∧ X.2.2.trace = -X.1 := by
  obtain ⟨l, q, m⟩ := X
  obtain ⟨hs, ht⟩ := hX
  have h1 : star l = -l := congrArg Prod.fst hs
  have h2 : star q = -q := congrArg (fun z => z.2.1) hs
  have h3 : star m = -m := congrArg (fun z => z.2.2) hs
  have hl : l.re = 0 := by
    have := congrArg Complex.re h1; simp at this; linarith
  have hq : q.re = 0 := by
    have := congrArg (fun z : Quaternion ℝ => z.re) h2; simp at this; linarith
  refine ⟨hl, hq, h3, ?_⟩
  rw [traceH_eq] at ht
  have hw : (weakMat l (quatM2 q)).trace = 0 := by
    obtain ⟨e0, -, -, e3⟩ := quatM2_entries q
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, weakMat, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
    rw [e0, e3, hq]
    apply Complex.ext <;> simp [hl]
  have hc : (colourMat l m).trace = l + m.trace := by
    simp [Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_three, colourMat]; ring
  simp only [piWeak_apply, piColour_apply, hw, hc] at ht
  linear_combination ht / 4

section Colour
variable (s : Matrix (Fin 3) (Fin 3) ℂ)

theorem e00_mul_C0 : e00 * colourMat 0 s = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem C0_mul_e00 : colourMat 0 s * e00 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem ePc_mul_C0 : ePc * colourMat 0 s = colourMat 0 s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem C0_mul_ePc : colourMat 0 s * ePc = colourMat 0 s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem e20_mul_C0 : e20 * colourMat 0 s = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem C0_mul_e02 : colourMat 0 s * e02 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem e00_mul_C0_mul (Z : HFBlock) : e00 * (colourMat 0 s * Z) = 0 := by
  rw [← mul_assoc, e00_mul_C0, Matrix.zero_mul]
theorem C0_mul_e00_mul (Z : HFBlock) : colourMat 0 s * (e00 * Z) = 0 := by
  rw [← mul_assoc, C0_mul_e00, Matrix.zero_mul]
theorem ePc_mul_C0_mul (Z : HFBlock) : ePc * (colourMat 0 s * Z) = colourMat 0 s * Z := by
  rw [← mul_assoc, ePc_mul_C0]
theorem C0_mul_ePc_mul (Z : HFBlock) : colourMat 0 s * (ePc * Z) = colourMat 0 s * Z := by
  rw [← mul_assoc, C0_mul_ePc]
theorem e20_mul_C0_mul (Z : HFBlock) : e20 * (colourMat 0 s * Z) = 0 := by
  rw [← mul_assoc, e20_mul_C0, Matrix.zero_mul]
theorem C0_mul_e02_mul (Z : HFBlock) : colourMat 0 s * (e02 * Z) = 0 := by
  rw [← mul_assoc, C0_mul_e02, Matrix.zero_mul]

end Colour

/-- The colour directions commute with every `D(Y)` (colour is never broken). -/
theorem commute_adGen_colour_diracY (s : Matrix (Fin 3) (Fin 3) ℂ) (Y : Yukawa) :
    adGen (0, 0, s) * diracY Y = diracY Y * adGen (0, 0, s) := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  have hW : piWeak ((0 : ℂ), (0 : Quaternion ℝ), s) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat]
  simp only [Module.End.mul_apply, adGen, LinearMap.sub_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hW, piColour_apply, Matrix.zero_mul, Matrix.mul_zero,
    zero_sub, sub_zero, Prod.mk_sub_mk]
  refine Prod.ext ?_ ?_ <;>
    simp only [diracY_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, e00_mul_C0, C0_mul_e00, ePc_mul_C0, C0_mul_ePc, e20_mul_C0, C0_mul_e02,
      e00_mul_C0_mul, C0_mul_e00_mul, ePc_mul_C0_mul, C0_mul_ePc_mul, e20_mul_C0_mul, C0_mul_e02_mul,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, smul_neg, neg_add, neg_zero, add_zero, zero_add] <;>
    abel

/-- Reading two entries of the commutator at one right-handed source, per Dirac coupling. -/
theorem quat_of_commute {X : AFinite} {Y : Yukawa} (hY : HasDirac Y)
    (h : adGen X * diracY Y = diracY Y * adGen X) :
    (quatM2 X.2.1 1 0 = 0 ∧ quatM2 X.2.1 0 0 = X.1) ∨ (quatM2 X.2.1 0 1 = 0 ∧ quatM2 X.2.1 1 1 = star X.1) := by
  obtain ⟨l, q, m⟩ := X
  simp only
  rcases hY with hν | he | hu | hd
  · left
    have k := LinearMap.congr_fun h vNuR
    simp only [Module.End.mul_apply, diracY_vNuR] at k
    have a := congrArg (fun p : HFGen => p.1 1 0) k
    have b := congrArg (fun p : HFGen => p.1 0 0) k
    simp only [adGen_fst, (diracY_fst_entries Y _).1, (diracY_fst_entries Y _).2.1] at a b
    simp [Fin.sum_univ_four, weakMat, colourMat, vNuR, wNuL, wNuRbar, single_apply] at a b
    refine ⟨by simpa [hν] using a, ?_⟩
    have : Y.nu * (quatM2 q 0 0 - l) = 0 := by linear_combination b
    simpa [hν, sub_eq_zero] using this
  · right
    have k := LinearMap.congr_fun h vER
    simp only [Module.End.mul_apply, diracY_vER] at k
    have a := congrArg (fun p : HFGen => p.1 0 0) k
    have b := congrArg (fun p : HFGen => p.1 1 0) k
    simp only [adGen_fst, (diracY_fst_entries Y _).1, (diracY_fst_entries Y _).2.1] at a b
    simp [Fin.sum_univ_four, weakMat, colourMat, vER, wEL, single_apply] at a b
    refine ⟨by simpa [he] using a, ?_⟩
    have h0 : Y.e * (quatM2 q 1 1 - (starRingEnd ℂ) l) = 0 := by linear_combination b
    have h1 := (mul_eq_zero.mp h0).resolve_left he
    rw [sub_eq_zero] at h1
    exact h1
  · left
    have k := LinearMap.congr_fun h vUR
    simp only [Module.End.mul_apply, diracY_vUR] at k
    have a := congrArg (fun p : HFGen => p.1 1 1) k
    have b := congrArg (fun p : HFGen => p.1 0 1) k
    simp only [adGen_fst, (diracY_fst_entries Y _).2.2.1, (diracY_fst_entries Y _).2.2.2] at a b
    simp [Fin.sum_univ_four, weakMat, colourMat, vUR, wUL, single_apply] at a b
    refine ⟨by simpa [hu] using a, ?_⟩
    have : Y.u * (quatM2 q 0 0 - l) = 0 := by linear_combination b
    simpa [hu, sub_eq_zero] using this
  · right
    have k := LinearMap.congr_fun h vDR
    simp only [Module.End.mul_apply, diracY_vDR] at k
    have a := congrArg (fun p : HFGen => p.1 0 1) k
    have b := congrArg (fun p : HFGen => p.1 1 1) k
    simp only [adGen_fst, (diracY_fst_entries Y _).2.2.1, (diracY_fst_entries Y _).2.2.2] at a b
    simp [Fin.sum_univ_four, weakMat, colourMat, vDR, wDL, single_apply] at a b
    refine ⟨by simpa [hd] using a, ?_⟩
    have h0 : Y.d * (quatM2 q 1 1 - (starRingEnd ℂ) l) = 0 := by linear_combination b
    have h1 := (mul_eq_zero.mp h0).resolve_left hd
    rw [sub_eq_zero] at h1
    exact h1

/-- ★★ **The unbroken directions of `𝔰𝔲(A_F)` at `D(Y)` are the photon and colour.** -/
theorem unbroken_iff {X : AFinite} (hX : IsSuAF X) {Y : Yukawa} (hY : HasDirac Y) :
    adGen X * diracY Y = diracY Y * adGen X ↔
      ∃ c : ℝ, ∃ s : Matrix (Fin 3) (Fin 3) ℂ, star s = -s ∧ s.trace = 0 ∧ X = qGen c + (0, 0, s) := by
  obtain ⟨hl, hq, hm, htr⟩ := isSuAF_parts hX
  obtain ⟨l, q, m⟩ := X
  simp only at hl hq hm htr
  constructor
  · intro h
    have key := quat_of_commute (X := (l, q, m)) hY h
    simp only at key
    obtain ⟨e00', e10', e01', e11'⟩ := quatM2_entries q
    have hqJK : q.imJ = 0 ∧ q.imK = 0 := by
      rcases key with ⟨k1, -⟩ | ⟨k1, -⟩
      · rw [e10'] at k1
        have h1 := congrArg Complex.re k1
        have h2 := congrArg Complex.im k1
        simp at h1 h2
        exact ⟨h1, h2⟩
      · rw [e01'] at k1
        have h1 := congrArg Complex.re k1
        have h2 := congrArg Complex.im k1
        simp at h1 h2
        exact ⟨h1, h2⟩
    have hqI : q.imI = l.im := by
      rcases key with ⟨-, k2⟩ | ⟨-, k2⟩
      · rw [e00'] at k2
        have := congrArg Complex.im k2
        simpa [hq] using this
      · rw [e11'] at k2
        have := congrArg Complex.im k2
        simp [hq] at this
        linarith
    set α := l.im with hα
    have hlα : l = (α : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hl, hα]
    refine ⟨2 * α, m + (((α / 3 : ℝ) : ℂ) * Complex.I) • 1, ?_, ?_, ?_⟩
    · rw [star_add, hm, star_smul, star_one]
      simp [Complex.conj_ofReal]
      abel
    · rw [Matrix.trace_add, htr, Matrix.trace_smul, Matrix.trace_one, hlα]
      simp
      push_cast
      ring
    · have hqv : q = ⟨0, α, 0, 0⟩ := by
        ext <;> simp [hq, hqI, hqJK.1, hqJK.2, hα]
      simp only [qGen, u1Gen, t3Gen, Prod.mk_add_mk, add_zero, zero_add, hlα, hqv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp only
        rw [← add_assoc, add_comm _ m, add_assoc, ← add_smul]
        push_cast
        ring_nf
        simp
  · rintro ⟨c, s, -, -, hXe⟩
    rw [hXe, adGen_add, add_mul, mul_add, commute_adGen_qGen_diracY, commute_adGen_colour_diracY]

/-! ### Witnesses -/

theorem bimodL_vNuR (a : AFinite) : bimodLCCM a vNuR = a.1 • vNuR := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bimodLCCM, L, vNuR, weakMat, colourMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      single_apply]
theorem bimodR_vNuR (a : AFinite) : bimodRCCM a vNuR = a.1 • vNuR := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bimodRCCM, R_op, vNuR, weakMat, colourMat, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem bimodL_wNuRbar (a : AFinite) : bimodLCCM a wNuRbar = a.1 • wNuRbar := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bimodLCCM, L, wNuRbar, weakMat, colourMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, single_apply]
theorem bimodR_wNuRbar (a : AFinite) : bimodRCCM a wNuRbar = a.1 • wNuRbar := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bimodRCCM, R_op, wNuRbar, weakMat, colourMat, Matrix.mul_apply, Fin.sum_univ_four, single_apply]

theorem adGen_vNuR (X : AFinite) : adGen X vNuR = 0 := by
  simp [adGen, bimodL_vNuR, bimodR_vNuR]
theorem adGen_wNuRbar (X : AFinite) : adGen X wNuRbar = 0 := by
  simp [adGen, bimodL_wNuRbar, bimodR_wNuRbar]

theorem bimodR_smul (a : AFinite) (c : ℂ) (p : HFGen) : bimodRCCM a (c • p) = c • bimodRCCM a p := by
  obtain ⟨x, y⟩ := p
  simp [bimodRCCM, R_op, Matrix.smul_mul]

theorem adGen_smul (X : AFinite) (c : ℂ) (p : HFGen) : adGen X (c • p) = c • adGen X p := by
  simp [adGen, bimodL_smul, bimodR_smul, smul_sub]

theorem diracY_majorana_apply (R : ℂ) (p : HFGen) :
    diracY ⟨0, 0, 0, 0, R⟩ p = (R * p.2 0 2) • vNuR + (star R * p.1 2 0) • wNuRbar := by
  obtain ⟨x, y⟩ := p
  simp only [diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single, e31_eq_single,
    ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vNuR, wNuRbar, single_apply]

theorem adGen_fst_20 (X : AFinite) (p : HFGen) : (adGen X p).1 2 0 = 0 := by
  rw [adGen_fst]; simp [Fin.sum_univ_four, weakMat, colourMat]; ring

theorem adGen_snd_02 (X : AFinite) (p : HFGen) : (adGen X p).2 0 2 = 0 := by
  simp [adGen, bimodLCCM, bimodRCCM, L, R_op, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
    weakMat, colourMat]; ring

/-- `[VW]` **Q-W2.** With no Dirac coupling, every direction of `A_F` commutes with `D`: the Majorana term alone breaks
nothing, because `π` and `π°` act on both `ν_R` and `ν̄_R` by the same `λ`. (Stronger than designed: no `𝔰𝔲`
hypothesis is needed.) -/
theorem unbroken_majorana_only (X : AFinite) (R : ℂ) :
    adGen X * diracY ⟨0, 0, 0, 0, R⟩ = diracY ⟨0, 0, 0, 0, R⟩ * adGen X := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, diracY_majorana_apply, map_add, adGen_smul, adGen_vNuR, adGen_wNuRbar,
    smul_zero, add_zero, adGen_fst_20, adGen_snd_02, mul_zero, zero_smul]

/-- `[VW]` **Q-W3.** Hypercharge alone is broken by any Dirac coupling. -/
theorem hypercharge_broken {α : ℝ} (hα : α ≠ 0) {Y : Yukawa} (hY : HasDirac Y) :
    adGen (u1Gen α (-α / 3)) * diracY Y ≠ diracY Y * adGen (u1Gen α (-α / 3)) := by
  intro h
  have key := quat_of_commute hY h
  simp only [u1Gen, map_zero, Matrix.zero_apply] at key
  rcases key with ⟨-, k⟩ | ⟨-, k⟩
  · have := congrArg Complex.im k; simp at this; exact hα this.symm
  · have := congrArg Complex.im k; simp at this; exact hα this

end Compatibility.NCG
