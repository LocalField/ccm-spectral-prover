import CCM.NCG.Krajewski

/-!
# Unimodularity and hypercharge on the Krajewski nodes of `F`, one generation

**Prediction (written before this file).** In the `U(1)` direction `X = (iα, 0, iβ·1₃)` of `𝔲(A_F)`, the complex trace
of `π(X)` on `H_F` is `4i(α + 3β)`, so unimodularity forces `β = −α/3`. The adjoint generator `π(X) − π°(X)` (the
derivative of `u ↦ π(u) J π(u) J⁻¹ = π(u) π°(u*)`, with `X* = −X`) then acts on the six particle nodes by
`iα · (−1, 1/3, 0, −2, 4/3, −2/3)`: the Standard Model hypercharges `Y` (normalisation `Q = T₃ + Y/2`) of lepton-L,
quark-L, `ν_R`, `e_R`, `u_R`, `d_R`. Antiparticle nodes carry the negatives. Refuting test: any other ratio.

* `traceH_eq`: the complex trace of `π(a)` on `H_F` is `4 tr π_weak(a) + 4 tr π_colour(a)`.
* ★ `unimodular_iff`: `tr_{H_F} π(X) = 0 ↔ β = −α/3`.
* ★ `adGen_nodeP`, `adGen_nodePbar`: on the unimodular direction, node `k` has charge `α · hyp k`, antiparticle
  `−α · hyp k`, with `hyp = (−1, 1/3, 0, −2, 4/3, −2/3)`.
* `charges_prop_hyp_iff` (vacuity witness): the node charges at `(α, β)` are proportional to `hyp`
  iff `β = −α/3`. Without unimodularity they are not the Standard Model's: at `β = 0`, quark-L has charge `0`.

Scope: the Lie-algebra `U(1)` direction only. The `SU(2)` and `SU(3)` parts are traceless and do not enter. The
group-level statement, `SU(A_F)` ≅ `U(1) × SU(2) × SU(3)` modulo a finite group, is not built here.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Unimodularity -/

/-- The `U(1)` direction of `𝔲(A_F)`: `λ = iα`, no quaternion part, `m = iβ · 1₃`. -/
noncomputable def u1Gen (α β : ℝ) : AFinite := ((α : ℂ) * Complex.I, 0, ((β : ℂ) * Complex.I) • 1)

/-- `π(a)` as a `ℂ`-linear map on `H_F`. -/
noncomputable def piC (a : AFinite) : HFGen →ₗ[ℂ] HFGen :=
  (LinearMap.mulLeftRight ℂ (piWeak a, 1)).prodMap (LinearMap.mulLeftRight ℂ (piColour a, 1))

theorem piC_apply (a : AFinite) (p : HFGen) : piC a p = bimodLCCM a p := by
  simp [piC, bimodLCCM, L]

/-- The complex trace of `π(a)` on `H_F`. -/
noncomputable def traceH (a : AFinite) : ℂ := LinearMap.trace ℂ HFGen (piC a)

theorem traceH_eq (a : AFinite) : traceH a = 4 * (piWeak a).trace + 4 * (piColour a).trace := by
  simp only [traceH, piC, LinearMap.trace_prodMap', KOPairing.traceC_mulLeftRight,
    Matrix.trace_one, Fintype.card_fin]
  push_cast; ring

/-- ★ **Unimodularity fixes the `U(1)` direction**: `tr_{H_F} π(X) = 0` iff `β = −α/3`. -/
theorem unimodular_iff (α β : ℝ) : traceH (u1Gen α β) = 0 ↔ β = -α / 3 := by
  rw [traceH_eq]
  have h : 4 * (piWeak (u1Gen α β)).trace + 4 * (piColour (u1Gen α β)).trace
      = ((4 * (α + 3 * β) : ℝ) : ℂ) * Complex.I := by
    simp [u1Gen, weakMat, colourMat, Matrix.trace, Fin.sum_univ_four, Complex.conj_ofReal, Matrix.one_apply]
    push_cast; ring
  rw [h, mul_eq_zero, Complex.ofReal_eq_zero]
  simp only [Complex.I_ne_zero, or_false]
  constructor <;> intro h' <;> linarith

/-! ## §2  The adjoint generator on the nodes -/

/-- The infinitesimal gauge action `π(X) − π°(X)`. -/
noncomputable def adGen (X : AFinite) : HFGen →ₗ[ℝ] HFGen := bimodLCCM X - bimodRCCM X

/-- Charge of the left action on particle node `k` (`λ` on `ν_R, u_R`, `λ̄` on `e_R, d_R`, none on the doublets). -/
noncomputable def lq (α : ℝ) : Fin 6 → ℂ := ![0, 0, α * Complex.I, -(α * Complex.I), α * Complex.I, -(α * Complex.I)]
/-- Charge of the right action on particle node `k` (`λ` on lepton nodes, `β` on quark nodes). -/
noncomputable def rq (α β : ℝ) : Fin 6 → ℂ :=
  ![α * Complex.I, β * Complex.I, α * Complex.I, α * Complex.I, β * Complex.I, β * Complex.I]

theorem weakMat_u1_nodeMask (α : ℝ) (k : Fin 6) (x : HFBlock) :
    weakMat ((α : ℂ) * Complex.I) (quatM2 0) * (nodeMask k ⊙ x) = lq α k • (nodeMask k ⊙ x) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMask_apply', Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [weakMat, lq, node, Complex.conj_ofReal]

theorem nodeMask_colour_u1 (α β : ℝ) (k : Fin 6) (x : HFBlock) :
    (nodeMask k ⊙ x) * colourMat ((α : ℂ) * Complex.I) (((β : ℂ) * Complex.I) • 1) = rq α β k • (nodeMask k ⊙ x) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMask_apply', Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [colourMat, rq, node, Matrix.one_apply] <;> ring

theorem colour_u1_nodeMaskH (α β : ℝ) (k : Fin 6) (y : HFBlock) :
    colourMat ((α : ℂ) * Complex.I) (((β : ℂ) * Complex.I) • 1) * ((nodeMask k)ᴴ ⊙ y) =
      rq α β k • ((nodeMask k)ᴴ ⊙ y) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMaskH_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [colourMat, rq, node, Matrix.one_apply] <;> ring

theorem nodeMaskH_weakMat_u1 (α : ℝ) (k : Fin 6) (y : HFBlock) :
    ((nodeMask k)ᴴ ⊙ y) * weakMat ((α : ℂ) * Complex.I) (quatM2 0) = lq α k • ((nodeMask k)ᴴ ⊙ y) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMaskH_apply, Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [weakMat, lq, node, Complex.conj_ofReal] <;> ring

/-- On any `U(1)` direction, node `k` carries charge `lq − rq`. -/
theorem adGen_u1_nodeP (α β : ℝ) (k : Fin 6) (p : HFGen) :
    adGen (u1Gen α β) (nodeP k p) = (lq α k - rq α β k) • nodeP k p := by
  refine Prod.ext ?_ ?_
  · simp only [adGen, LinearMap.sub_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, piWeak_apply, piColour_apply, u1Gen, nodeP_apply, Prod.fst_sub, Prod.smul_fst]
    rw [weakMat_u1_nodeMask, nodeMask_colour_u1, sub_smul]
  · simp [adGen, bimodLCCM, bimodRCCM, L, R_op]

theorem adGen_u1_nodePbar (α β : ℝ) (k : Fin 6) (p : HFGen) :
    adGen (u1Gen α β) (nodePbar k p) = (rq α β k - lq α k) • nodePbar k p := by
  refine Prod.ext ?_ ?_
  · simp [adGen, bimodLCCM, bimodRCCM, L, R_op]
  · simp only [adGen, LinearMap.sub_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, piWeak_apply, piColour_apply, u1Gen, nodePbar_apply, Prod.snd_sub, Prod.smul_snd]
    rw [colour_u1_nodeMaskH, nodeMaskH_weakMat_u1, sub_smul]

/-- The Standard Model hypercharges of the six particle nodes (`Q = T₃ + Y/2`). -/
noncomputable def hyp : Fin 6 → ℝ := ![-1, 1 / 3, 0, -2, 4 / 3, -2 / 3]

theorem lq_sub_rq_unimodular (α : ℝ) (k : Fin 6) :
    lq α k - rq α (-α / 3) k = ((α * hyp k : ℝ) : ℂ) * Complex.I := by
  fin_cases k <;> simp [lq, rq, hyp] <;> push_cast <;> ring

/-- ★ **Hypercharge**: on the unimodular `U(1)` direction, particle node `k` has charge `α · hyp k`. -/
theorem adGen_nodeP (α : ℝ) (k : Fin 6) (p : HFGen) :
    adGen (u1Gen α (-α / 3)) (nodeP k p) = (((α * hyp k : ℝ) : ℂ) * Complex.I) • nodeP k p := by
  rw [adGen_u1_nodeP, lq_sub_rq_unimodular]

/-- ★ Antiparticle node `k̄` has the opposite charge. -/
theorem adGen_nodePbar (α : ℝ) (k : Fin 6) (p : HFGen) :
    adGen (u1Gen α (-α / 3)) (nodePbar k p) = (-(((α * hyp k : ℝ) : ℂ) * Complex.I)) • nodePbar k p := by
  rw [adGen_u1_nodePbar, ← neg_sub, lq_sub_rq_unimodular]

/-! ## §3  Vacuity witness: the charges are the Standard Model's only on the unimodular direction -/

/-- The node charges (divided by `i`) at a general `U(1)` direction. -/
def charge (α β : ℝ) : Fin 6 → ℝ := ![-α, -β, 0, -2 * α, α - β, -α - β]

theorem lq_sub_rq (α β : ℝ) (k : Fin 6) : lq α k - rq α β k = (charge α β k : ℂ) * Complex.I := by
  fin_cases k <;> simp [lq, rq, charge] <;> push_cast <;> ring

/-- `[VW]` The charges are proportional to the Standard Model's iff `β = −α/3`. -/
theorem charges_prop_hyp_iff {α β : ℝ} : (∃ c : ℝ, ∀ k, charge α β k = c * hyp k) ↔ β = -α / 3 := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp [charge, hyp] at h0 h1
    linarith
  · rintro rfl
    refine ⟨α, fun k => ?_⟩
    fin_cases k <;> simp [charge, hyp] <;> ring

end Compatibility.NCG
