/-
# The Klein mirror on the finite triple

§11 G3 (2026-10-14/15) found that the product's spurious "anti-teacher" basin sits near `D♭ = Ω D* Ω`, with
`Ω = γ_B ⊗ U_L`. Numerically `Ω` commutes with the algebra, with `J` and with `γ` (to ~1e-16), so the teacher's
Klein orbit consists of **unitarily equivalent** real spectral triples. This file proves the finite (`F`) half of
that structure in the CCM vocabulary. The fuzzy factor `γ_B` is Python-only.

`U_L` (`mirrorUL`) is `−1` on the left-handed particles and antiparticles: `(X, Y) ↦ (−χX, −Yχ)`, with `χ` the
chirality matrix. It is minus the `(L, +R)` grading of the A2 enumeration. Proved here:

* `mirrorUL_eq_bimod` — **`U_L` is a gauge transformation**: `U_L = π(v)·π°(v)` with `v = (1, −1, 1) ∈ A_F`, the
  central `−1` of `SU(2)_L`, through CCM's own left and right actions.
* `commute_mirrorUL_bimodLCCM`, `commute_mirrorUL_swapJ`, `commute_mirrorUL_gammaMixGen` — it commutes with the
  algebra, the real structure and the grading.
* `anticommute_mirrorUL_yukawaS` — it **flips** the Yukawa block.
* `commute_mirrorUL_majoranaT` — it **fixes** the Majorana block.
* `mirrorUL_conj_diracCCM` — so `U_L D U_L = T − S`: the full Klein mirror `D ↦ −D + 2T` on `F`. The only thing
  that separates `D` from its mirror is the Majorana block, the modulus fluctuations cannot move
  (`commute_majoranaT_bimodLCCM`, G2a).
-/
import CCM.NCG.MajoranaInvisible
import CCM.NCG.DoubledKO

namespace Compatibility.NCG

open Matrix

/-- **`U_L`**: `−1` on the left-handed rows of the particle copy and the left-handed columns of the antiparticle
copy, `+1` elsewhere. -/
noncomputable def mirrorUL : HFGen →ₗ[ℝ] HFGen :=
  mk4 (L (R := ℝ) (-chiralityMatrix)) 0 0 (R_op (R := ℝ) (-chiralityMatrix))

@[simp] theorem mirrorUL_apply (p : HFGen) :
    mirrorUL p = (-chiralityMatrix * p.1, p.2 * -chiralityMatrix) := by
  simp [mirrorUL, L, R_op]

/-- `U_L² = 1`. -/
theorem mirrorUL_mul_self : mirrorUL * mirrorUL = 1 := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, Module.End.one_apply]
  refine Prod.ext ?_ ?_
  · simp only [neg_mul, mul_neg, ← mul_assoc, chiralityMatrix_mul_self, one_mul]
    exact neg_neg _
  · simp only [neg_mul, mul_neg, mul_assoc, chiralityMatrix_mul_self, mul_one]
    exact neg_neg _

/-! ## `U_L` is the central `−1` of `SU(2)_L`, acting through `π` and `π°` -/

/-- The gauge element `v = (1, −1, 1)`: the central `−1` of the quaternion (`SU(2)_L`) factor. -/
def vL : AFinite := (1, -1, 1)

theorem weakMat_one_neg_one : weakMat 1 (-1) = -chiralityMatrix := by
  rw [weakMat, chiralityMatrix]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem colourMat_one_one : colourMat 1 1 = 1 := by
  rw [colourMat]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem piWeak_vL : piWeak vL = -chiralityMatrix := by
  rw [piWeak_apply, vL]
  simp only [map_neg, map_one]
  exact weakMat_one_neg_one

theorem piColour_vL : piColour vL = 1 := by
  rw [piColour_apply, vL]
  exact colourMat_one_one

/-- ★ **`U_L = π(v)·π°(v)`**: a gauge transformation, built from CCM's left action (weak on particles,
colour on antiparticles) and right action (colour on particles, weak on antiparticles). -/
theorem mirrorUL_eq_bimod : mirrorUL = bimodLCCM vL * bimodRCCM vL := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, piWeak_vL, piColour_vL, mul_one, one_mul]

/-! ## `U_L` commutes with the algebra, `J` and `γ` -/

/-- `[U_L, π(a)] = 0` for every `a ∈ A_F`. -/
theorem commute_mirrorUL_bimodLCCM (a : AFinite) : Commute mirrorUL (bimodLCCM a) := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply,
    piWeak_apply, piColour_apply]
  refine Prod.ext ?_ ?_
  · simp only [neg_mul, mul_neg, ← mul_assoc, chirality_commute_weakMat]
  · simp only [mul_assoc]

/-- `[U_L, J] = 0`. -/
theorem commute_mirrorUL_swapJ : Commute mirrorUL swapJ := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, swapJ_apply]
  have hχ : chiralityMatrixᴴ = chiralityMatrix := chiralityMatrix_isHermitian
  refine Prod.ext ?_ ?_
  · simp only [conjTranspose_mul, conjTranspose_neg, hχ, neg_mul, mul_neg]
  · simp only [conjTranspose_mul, conjTranspose_neg, hχ, neg_mul, mul_neg]

/-- `[U_L, γ] = 0` for the grading `Γm` (`gammaMixGen`). -/
theorem commute_mirrorUL_gammaMixGen : Commute mirrorUL gammaMixGen := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, gammaMixGen_apply]
  refine Prod.ext ?_ ?_
  · simp only [neg_mul, mul_neg, ← mul_assoc]
  · simp only [neg_mul, mul_neg, mul_assoc]

/-! ## `U_L` flips the Yukawa block and fixes the Majorana block -/

/-- ★ **`U_L S = −S U_L`**: the Yukawa block is odd under the mirror. -/
theorem anticommute_mirrorUL_yukawaS : mirrorUL * yukawaS = -(yukawaS * mirrorUL) := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, mirrorUL_apply, yukawaS, mk4_apply, yukawaE, yukawaEBar,
    LinearMap.add_apply, LinearMap.mulLeftRight_apply, LinearMap.zero_apply, add_zero, zero_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_neg, mul_add, neg_mul, mul_neg, neg_add_rev, mul_assoc, chi_e13_mul,
      chi_e31_mul, e13_chi_mul, e31_chi_mul]
    abel
  · simp only [Prod.snd_neg, add_mul, neg_mul, mul_neg, neg_add_rev, mul_assoc, e31_chi, e13_chi,
      chi_e31, chi_e13]
    abel

/-- ★ **`U_L T = T U_L`**: the Majorana block is even under the mirror (`ν_R`, `ν̄_R` are right-handed). -/
theorem commute_mirrorUL_majoranaT : Commute mirrorUL majoranaT := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, mirrorUL_apply, majoranaT, mk4_apply, majoranaR, majoranaRAdj,
    LinearMap.mulLeftRight_apply, LinearMap.zero_apply, add_zero, zero_add]
  refine Prod.ext ?_ ?_
  · simp only [neg_mul, mul_neg, mul_assoc, chi_e20_mul, chi_e20]
  · simp only [neg_mul, mul_neg, mul_assoc, e02_chi, e02_chi_mul]

/-- ★★ **The Klein mirror on `F`**: `U_L D U_L = T − S`, i.e. `D ↦ −D + 2T`. The mirror fixes every structure
(`π`, `J`, `γ`) and moves `D` only through its Majorana block. -/
theorem mirrorUL_conj_diracCCM : mirrorUL * diracCCM * mirrorUL = majoranaT - yukawaS := by
  have hU : ∀ p : HFGen, mirrorUL (mirrorUL p) = p := fun p => by
    simpa using congrArg (fun f : HFGen →ₗ[ℝ] HFGen => f p) mirrorUL_mul_self
  have h1 : mirrorUL * yukawaS * mirrorUL = -yukawaS := by
    refine LinearMap.ext fun p => ?_
    have hA := congrArg (fun f : HFGen →ₗ[ℝ] HFGen => f (mirrorUL p)) anticommute_mirrorUL_yukawaS
    simp only [Module.End.mul_apply, LinearMap.neg_apply] at hA ⊢
    rw [hA, hU]
  have h2 : mirrorUL * majoranaT * mirrorUL = majoranaT := by
    rw [(commute_mirrorUL_majoranaT).eq, mul_assoc, mirrorUL_mul_self, mul_one]
  rw [diracCCM_eq_add, mul_add, add_mul, h1, h2]
  abel

/-! ## Vacuity witnesses -/

/-- `[VW]` The mirror is not the identity: it is `−1` on a left-handed electron state. -/
theorem mirrorUL_ne_one : mirrorUL ≠ 1 := by
  intro h
  have h1 := congrArg (fun f : HFGen →ₗ[ℝ] HFGen => (f (e00, 0)).1 0 0) h
  simp only [mirrorUL_apply, Module.End.one_apply] at h1
  rw [chiralityMatrix, e00] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h1
  norm_num at h1

/-- `[VW]` The Majorana block is not odd under the mirror: if it were, `U_L` would anticommute with all of `D`,
and the mirror would be an exact symmetry of `D²` with no separating term. -/
theorem majoranaT_ne_zero : majoranaT ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : HFGen →ₗ[ℝ] HFGen => (f (0, e02)).1 2 0) h
  simp only [majoranaT, mk4_apply, majoranaR, LinearMap.mulLeftRight_apply, LinearMap.zero_apply,
    zero_add, Prod.fst_zero] at h1
  rw [e20, e02] at h1
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h1

end Compatibility.NCG
