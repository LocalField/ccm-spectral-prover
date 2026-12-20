import CCM.NCG.Moduli

/-!
# The stabiliser of a generic `D(Y)`, one generation

**Prediction (written before this file).** For generic `Y` (all five couplings nonzero), the node phases fixing `D(Y)`
are exactly `(s, w, s, s, w, w)` with `s = ±1` and `|w| = 1`: a `U(1)` on the quark nodes times `ℤ/2` on the lepton nodes.
More strongly, *any* symmetry of the triple fixing `D(Y)` acts on every lepton line by one sign (`ν̄_R` included) and on
the quark lines by one phase. The sign is forced because `J` pairs `ν_R` with `ν̄_R` and the Majorana edge joins them, so
the `ν_R` scalar equals its own conjugate. Vacuity witness: with `Y_R = 0` the lepton phase `i` fixes `D(Y)`.

* `rotY_eq_self_iff`: the stabiliser inside the node phases.
* ★ `stabiliser_lines`: every symmetry `U` (`IsTripleSym`) with `U D(Y) = D(Y) U` acts by a sign `s = ±1` on the lepton
  lines `ν_R, e_R, ν_L, e_L, ν̄_R` and by one unit phase `w` on the quark lines `u_R, d_R, u_L, d_L` (colour 1).
* `stab_needs_majorana` `[VW]`: without the Majorana term, lepton number survives (phase `i`).

That every symmetry is a node phase, so that the symmetry group is exactly the 6-torus, is proved in
`SymmetryTorus.lean` (`isTripleSym_iff`, `tripleSymEquiv`; the full stabiliser as a group, `tripleStabEquiv`).
-/

namespace Compatibility.NCG

open Matrix

/-- All five couplings nonzero. -/
def IsGeneric (Y : Yukawa) : Prop := Y.nu ≠ 0 ∧ Y.e ≠ 0 ∧ Y.u ≠ 0 ∧ Y.d ≠ 0 ∧ Y.R ≠ 0

/-! ## §1  Inside the node phases -/

theorem eq_of_mul_star_eq_one {a b : ℂ} (hb : star b * b = 1) (h : a * star b = 1) : a = b := by
  have := congrArg (· * b) h
  simp only [mul_assoc, hb, mul_one, one_mul] at this
  exact this

theorem coeff_eq_one {c z : ℂ} (hz : z ≠ 0) (h : c * z = z) : c = 1 :=
  mul_right_cancel₀ hz (h.trans (one_mul z).symm)

/-- ★ **The stabiliser among node phases**: for generic `Y`, `rot u Y = Y` iff the lepton nodes share a sign and the
quark nodes share a phase. -/
theorem rotY_eq_self_iff {u : Fin 6 → ℂ} (hu : IsUnitPhase u) {Y : Yukawa} (hY : IsGeneric Y) :
    rotY u Y = Y ↔ (u 2 = 1 ∨ u 2 = -1) ∧ u 0 = u 2 ∧ u 3 = u 2 ∧ u 4 = u 1 ∧ u 5 = u 1 := by
  obtain ⟨hν, he, hu', hd, hR⟩ := hY
  constructor
  · intro h
    have h1 : u 0 * star (u 2) * Y.nu = Y.nu := congrArg Yukawa.nu h
    have h2 : u 0 * star (u 3) * Y.e = Y.e := congrArg Yukawa.e h
    have h3 : u 1 * star (u 4) * Y.u = Y.u := congrArg Yukawa.u h
    have h4 : u 1 * star (u 5) * Y.d = Y.d := congrArg Yukawa.d h
    have h5 : u 2 * u 2 * Y.R = Y.R := congrArg Yukawa.R h
    have e02 := eq_of_mul_star_eq_one (hu 2) (coeff_eq_one hν h1)
    have e03 := eq_of_mul_star_eq_one (hu 3) (coeff_eq_one he h2)
    have e14 := eq_of_mul_star_eq_one (hu 4) (coeff_eq_one hu' h3)
    have e15 := eq_of_mul_star_eq_one (hu 5) (coeff_eq_one hd h4)
    exact ⟨mul_self_eq_one_iff.mp (coeff_eq_one hR h5), e02, e03 ▸ e02.symm ▸ rfl, e14.symm, e15.symm⟩
  · rintro ⟨h2, h0, h3, h4, h5⟩
    have hs : u 2 * u 2 = 1 := by rcases h2 with h | h <;> rw [h] <;> norm_num
    have hm2 := hu.mul_star 2
    have hm1 := hu.mul_star 1
    simp only [rotY, h0, h3, h4, h5, hm2, hm1, hs, one_mul]

/-! ## §2  Every symmetry fixing a generic `D(Y)` -/

theorem swapJ_smul (c : ℂ) (p : HFGen) : swapJ (c • p) = star c • swapJ p := by
  obtain ⟨x, y⟩ := p
  simp [conjTranspose_smul]

theorem swapJ_vNuR : swapJ vNuR = wNuRbar := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> simp [vNuR, wNuRbar, conjTranspose_apply, single_apply, eq_comm]

theorem bimodL_smul (a : AFinite) (c : ℂ) (p : HFGen) : bimodLCCM a (c • p) = c • bimodLCCM a p := by
  obtain ⟨x, y⟩ := p
  simp [bimodLCCM, L, Matrix.mul_smul]

/-- The quaternion `j`. -/
noncomputable def aJ : AFinite := (0, jQuat, 0)

theorem bimodL_aJ_wNuL : bimodLCCM aJ wNuL = (-1 : ℂ) • wEL := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [aJ, bimodLCCM, L, quatM2_jQuat, qJ, weakMat, colourMat, wNuL, wEL, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, single_apply]

theorem bimodL_aJ_wUL : bimodLCCM aJ wUL = (-1 : ℂ) • wDL := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [aJ, bimodLCCM, L, quatM2_jQuat, qJ, weakMat, colourMat, wUL, wDL, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, single_apply]

theorem eq_one_or_neg_one_of_self_conj {c : ℂ} (h : star c = c) (hn : ‖c‖ = 1) : c = 1 ∨ c = -1 := by
  have hre : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp h
  rw [← hre, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases abs_eq (zero_le_one) |>.mp hn with h1 | h1
  · left; rw [← hre, h1]; simp
  · right; rw [← hre, h1]; simp

/-- ★ **The stabiliser of a generic `D(Y)`, on the node lines.** -/
theorem stabiliser_lines {U : HFGen →ₗ[ℝ] HFGen} (hU : IsTripleSym U) {Y : Yukawa} (hY : IsGeneric Y)
    (h : U * diracY Y = diracY Y * U) :
    ∃ s w : ℂ, (s = 1 ∨ s = -1) ∧ ‖w‖ = 1 ∧
      U vNuR = s • vNuR ∧ U vER = s • vER ∧ U wNuL = s • wNuL ∧ U wEL = s • wEL ∧ U wNuRbar = s • wNuRbar ∧
      U vUR = w • vUR ∧ U vDR = w • vDR ∧ U wUL = w • wUL ∧ U wDL = w • wDL := by
  obtain ⟨hν, he, hu, hd, hR⟩ := hY
  have hC := hU.cLinear
  have hL := hU.commL
  have hR' := hU.commR
  have hG := hU.commGamma
  have hiso : ∀ p, frobPairGen (U p) (U p) = frobPairGen p p := fun p => hU.isometry p p
  have hD := isCLinearGen_diracY Y
  -- the nine lines
  obtain ⟨cNuR, lNuR⟩ : ∃ c, U vNuR = c • vNuR := ⟨_, line_of (fun p => by
    rw [comm_prGm hC hG, comm_prRlep hC hR', comm_prL2 hC hL]) proj_nuR (by simp [vNuR])⟩
  obtain ⟨cER, lER⟩ : ∃ c, U vER = c • vER := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR', comm_prL3 hC hL]) proj_eR (by simp [vER])⟩
  obtain ⟨cUR, lUR⟩ : ∃ c, U vUR = c • vUR := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR', comm_prL2 hC hL]) proj_uR (by simp [vUR])⟩
  obtain ⟨cDR, lDR⟩ : ∃ c, U vDR = c • vDR := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR', comm_prL3 hC hL]) proj_dR (by simp [vDR])⟩
  obtain ⟨cNuL, lNuL⟩ : ∃ c, U wNuL = c • wNuL := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR', comm_prL0 hC hL]) proj_nuL (by simp [wNuL])⟩
  obtain ⟨cEL, lEL⟩ : ∃ c, U wEL = c • wEL := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR', comm_prL1 hC hL]) proj_eL (by simp [wEL])⟩
  obtain ⟨cUL, lUL⟩ : ∃ c, U wUL = c • wUL := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR', comm_prL0 hC hL]) proj_uL (by simp [wUL])⟩
  obtain ⟨cDL, lDL⟩ : ∃ c, U wDL = c • wDL := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR', comm_prL1 hC hL]) proj_dL (by simp [wDL])⟩
  obtain ⟨cNb, lNb⟩ : ∃ c, U wNuRbar = c • wNuRbar := ⟨_, line_of (fun p => by
    rw [comm_prGp hC hG, comm_prR0 hC hR', comm_prL2 hC hL]) proj_nuRbar (by simp [wNuRbar])⟩
  have uNuR := norm_one_of_line hiso lNuR (frobPairGen_single1 2 0)
  have uUR := norm_one_of_line hiso lUR (frobPairGen_single1 2 1)
  -- the edges, with `Y' = Y`
  have kNu := LinearMap.congr_fun h vNuR
  have kE := LinearMap.congr_fun h vER
  have kU := LinearMap.congr_fun h vUR
  have kD := LinearMap.congr_fun h vDR
  simp only [Module.End.mul_apply] at kNu kE kU kD
  rw [diracY_vNuR, map_add, cLinear_smul hC, cLinear_smul hC, lNuL, lNb, lNuR, cLinear_smul hD, diracY_vNuR]
    at kNu
  rw [diracY_vER, cLinear_smul hC, lEL, lER, cLinear_smul hD, diracY_vER] at kE
  rw [diracY_vUR, cLinear_smul hC, lUL, lUR, cLinear_smul hD, diracY_vUR] at kU
  rw [diracY_vDR, cLinear_smul hC, lDL, lDR, cLinear_smul hD, diracY_vDR] at kD
  have eNu := congrArg (fun p : HFGen => p.1 0 0) kNu
  have eRR := congrArg (fun p : HFGen => p.2 0 2) kNu
  have eE := congrArg (fun p : HFGen => p.1 1 0) kE
  have eU := congrArg (fun p : HFGen => p.1 0 1) kU
  have eD := congrArg (fun p : HFGen => p.1 1 1) kD
  simp [wNuL, wNuRbar, wEL, wUL, wDL, single_apply] at eNu eRR eE eU eD
  have cL_nu : cNuL = cNuR := mul_left_cancel₀ hν (by rw [eNu, mul_comm])
  have cL_e : cEL = cER := mul_left_cancel₀ he (by rw [eE, mul_comm])
  have cL_u : cUL = cUR := mul_left_cancel₀ hu (by rw [eU, mul_comm])
  have cL_d : cDL = cDR := mul_left_cancel₀ hd (by rw [eD, mul_comm])
  have cNb_eq : cNb = cNuR := mul_left_cancel₀ (star_ne_zero.mpr hR)
    (show (starRingEnd ℂ) Y.R * cNb = (starRingEnd ℂ) Y.R * cNuR by rw [eRR, mul_comm])
  -- `J` pairs `ν_R` with `ν̄_R`
  have kJ := LinearMap.congr_fun hU.commJ vNuR
  simp only [Module.End.mul_apply] at kJ
  rw [swapJ_vNuR, lNb, lNuR, swapJ_smul, swapJ_vNuR] at kJ
  have eJ := congrArg (fun p : HFGen => p.2 0 2) kJ
  simp [wNuRbar, single_apply] at eJ
  rw [cNb_eq] at eJ
  have hs : cNuR = 1 ∨ cNuR = -1 := eq_one_or_neg_one_of_self_conj eJ.symm uNuR
  -- the quaternion `j` ties the doublets
  have kq := LinearMap.congr_fun (hL aJ) wNuL
  simp only [Module.End.mul_apply] at kq
  rw [bimodL_aJ_wNuL, cLinear_smul hC, lEL, lNuL, bimodL_smul, bimodL_aJ_wNuL] at kq
  have eq1 := congrArg (fun p : HFGen => p.1 1 0) kq
  simp [wEL, single_apply] at eq1
  have kq' := LinearMap.congr_fun (hL aJ) wUL
  simp only [Module.End.mul_apply] at kq'
  rw [bimodL_aJ_wUL, cLinear_smul hC, lDL, lUL, bimodL_smul, bimodL_aJ_wUL] at kq'
  have eq2 := congrArg (fun p : HFGen => p.1 1 1) kq'
  simp [wDL, single_apply] at eq2
  refine ⟨cNuR, cUR, hs, uUR, lNuR, ?_, by rw [lNuL, cL_nu], ?_, by rw [lNb, cNb_eq], lUR, ?_, by rw [lUL, cL_u], ?_⟩
  · rw [lER, ← cL_e, eq1, cL_nu]
  · rw [lEL, eq1, cL_nu]
  · rw [lDR, ← cL_d, eq2, cL_u]
  · rw [lDL, eq2, cL_u]

/-! ## §3  Vacuity witness: without the Majorana term, lepton number survives -/

/-- The lepton phase `i`. -/
noncomputable def leptonI : Fin 6 → ℂ := ![Complex.I, 1, Complex.I, Complex.I, 1, 1]

/-- `[VW]` With `Y_R = 0` the lepton phase `i` (not `±1`) fixes `D(Y)`, so the sign in `stabiliser_lines` comes from
the Majorana term. -/
theorem stab_needs_majorana (nu e u d : ℂ) :
    IsUnitPhase leptonI ∧ rotY leptonI ⟨nu, e, u, d, 0⟩ = ⟨nu, e, u, d, 0⟩ ∧ leptonI 2 ≠ 1 ∧ leptonI 2 ≠ -1 := by
  refine ⟨fun k => ?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [leptonI, Complex.conj_I]
  · simp [rotY, leptonI, Complex.conj_I]
  · simp [leptonI, Complex.ext_iff]
  · simp [leptonI, Complex.ext_iff]

end Compatibility.NCG
