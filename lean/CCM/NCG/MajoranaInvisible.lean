import CCM.NCG.CCMDirac

/-! # The Majorana block is invisible to one-forms

**Measured first** (`FiniteDim_Model_Construction` §10c–§10d). M2 on `D(Y)`, run with the fixed one-form
window `span(π(A_F) ∪ {a[D₀, b]})`, has an exact second root for one teacher. It is lepton-only, has
`Y_ν = 0`, and remains a zero for every one-form window tried. Adding the Majorana operator
`|ν̄_R⟩⟨ν_R| + h.c.` to the window removes it (§10d). This file proves the structural half: under
CCM's action `π = bimodLCCM`, the Majorana block `T` of `diracCCM` **commutes with every `π(a)`**,
because the algebra acts on `ν_R` and on `ν̄_R` by the same scalar `λ`. So every one-form
`π(a)·[D, π(b)]` equals `π(a)·[S, π(b)]` with `S` the Yukawa part, and it is block-diagonal with
**no copy-crossing (Majorana) component**. This is the same fact by which `T` does not fluctuate
under order-one.

Vacuity witnesses (mandate #8):
- The forbidden left-handed term `majoranaLH_offDiag` (`ν_L ↔ ν̄_L`) does **not** commute with
  `π((0, 1, 0))`, so commuting with `π` is not automatic for off-diagonal blocks.
- The one-form of `diracCCM` is **not** zero: the Yukawa channel survives.

§5 (`FiniteDim_Model_Construction` §10e): **the lemma flips on the Pati–Salam algebra**
`A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ)`. On the embedded `A_F` the PS action is CCM's (`bimodLPS_embedPS`), so `T`
still commutes there. On all of `A_PS` it does not (`not_commute_majoranaT_bimodLPS`): M₄(ℂ) moves the
lepton slot, where `ν̄_R` sits, into the colour slots. So one-forms built from `A_PS` can carry the
Majorana channel.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Splitting `diracCCM` into its Yukawa and Majorana parts -/

/-- The Yukawa part of `diracCCM`: copy-diagonal (particle → particle, antiparticle → antiparticle). -/
noncomputable def yukawaS : HFGen →ₗ[ℝ] HFGen := mk4 yukawaE 0 0 yukawaEBar

/-- The Majorana part of `diracCCM`: copy-crossing, `ν_R ↔ ν̄_R` only. -/
noncomputable def majoranaT : HFGen →ₗ[ℝ] HFGen := mk4 0 majoranaR majoranaRAdj 0

theorem diracCCM_eq_add : diracCCM = yukawaS + majoranaT := by
  refine LinearMap.ext fun p => ?_
  simp [diracCCM, yukawaS, majoranaT]
  abel

/-! ## §2  The algebra acts on `ν_R` and `ν̄_R` by the same scalar -/

/-- `ν̄_R` sits in the lepton slot of the colour index: `e₂₀ · c(a) = λ · e₂₀`. -/
theorem e20_mul_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    e20 * colourMat l m = l • e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- `ν_R` sits in the `λ` slot of the weak index: `w(a) · e₂₀ = λ · e₂₀`. -/
theorem weakMat_mul_e20 (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    weakMat l q * e20 = l • e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, weakMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem e02_mul_weakMat (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    e02 * weakMat l q = l • e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, weakMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem colourMat_mul_e02 (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    colourMat l m * e02 = l • e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

/-! ## §3  The Majorana block commutes with `π`, so one-forms never see it -/

/-- ★ **`[T, π(a)] = 0` for every `a`.** Both twists vanish, because `ν_R` (weak `λ` slot) and `ν̄_R`
(colour lepton slot) carry the same `λ`. -/
theorem commute_majoranaT_bimodLCCM (a : AFinite) :
    ringCommutator majoranaT (bimodLCCM a) = 0 := by
  rw [majoranaT, bimodLCCM, ringCommutator_mk4_prodEnd, mk4_eq_zero_iff]
  refine ⟨by simp [ringCommutator], ?_, ?_, by simp [ringCommutator]⟩
  · refine LinearMap.ext fun x => ?_
    simp only [twistCommutator, LinearMap.sub_apply, Module.End.mul_apply, majoranaR, L,
      LinearMap.mulLeftRight_apply, LinearMap.mulLeft_apply, piWeak_apply, piColour_apply,
      LinearMap.zero_apply]
    rw [← mul_assoc e20, e20_mul_colourMat, ← mul_assoc, ← mul_assoc, weakMat_mul_e20,
      smul_mul_assoc, smul_mul_assoc, sub_self]
  · refine LinearMap.ext fun x => ?_
    simp only [twistCommutator, LinearMap.sub_apply, Module.End.mul_apply, majoranaRAdj, L,
      LinearMap.mulLeftRight_apply, LinearMap.mulLeft_apply, piWeak_apply, piColour_apply,
      LinearMap.zero_apply]
    rw [← mul_assoc e02, e02_mul_weakMat, ← mul_assoc, ← mul_assoc, colourMat_mul_e02,
      smul_mul_assoc, smul_mul_assoc, sub_self]

/-- A product action times a four-block operator acts blockwise. -/
theorem prodEnd_mul_mk4 (f g A B C D : HFBlock →ₗ[ℝ] HFBlock) :
    prodEnd f g * mk4 A B C D = mk4 (f * A) (f * B) (g * C) (g * D) := by
  refine LinearMap.ext fun p => ?_
  simp [prodEnd, Module.End.mul_apply]

/-- ★★ **One-forms of `diracCCM` have no Majorana component.** `π(a)·[D, π(b)]` is the one-form
of the Yukawa part alone, and it is block-diagonal: its copy-crossing blocks are `0`. So no window
built from `π(A_F)` and one-forms can contain the `ν_R ↔ ν̄_R` channel (§10d). -/
theorem oneForm_diracCCM (a b : AFinite) :
    bimodLCCM a * ringCommutator diracCCM (bimodLCCM b)
      = mk4 (L (R := ℝ) (piWeak a) * ringCommutator yukawaE (L (R := ℝ) (piWeak b))) 0 0
            (L (R := ℝ) (piColour a) * ringCommutator yukawaEBar (L (R := ℝ) (piColour b))) := by
  have hsplit : ringCommutator diracCCM (bimodLCCM b)
      = ringCommutator yukawaS (bimodLCCM b) + ringCommutator majoranaT (bimodLCCM b) := by
    rw [diracCCM_eq_add]; simp only [ringCommutator, add_mul, mul_add]; abel
  rw [hsplit, commute_majoranaT_bimodLCCM, add_zero, yukawaS, bimodLCCM, bimodLCCM,
    ringCommutator_mk4_prodEnd, prodEnd_mul_mk4]
  simp [twistCommutator]

/-! ## §4  Vacuity witnesses -/

/-- `[VW]` **Commuting with `π` is not automatic for an off-diagonal block.** The forbidden
left-handed term `ν_L ↔ ν̄_L` fails it at `a = (0, 1, 0)`: the quaternion unit acts on `ν_L` but
not on `ν̄_L`. At `p = (0, e₀₀)` the commutator returns `−e₀₀` in the first summand. -/
theorem not_commute_majoranaLH_bimodLCCM :
    ringCommutator (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) (bimodLCCM (0, 1, 0)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, e00)).1 0 0) h
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, bimodLCCM, prodEnd_apply,
    mk4_apply, LinearMap.zero_apply, zero_add, add_zero, majoranaLH_offDiag_apply, L,
    LinearMap.mulLeft_apply, piWeak_apply, piColour_apply, map_one, Prod.fst_sub,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four] at h1
  simp [weakMat, colourMat, e00] at h1

/-- `[VW]` **The one-form is not zero: the Yukawa channel survives.** At `a = 1`, `b = (0, 1, 0)` and
`p = (e₁₀, 0)` (an `e_L` state), the one-form returns `e₃₀` (`e_R`) in the first summand. -/
theorem oneForm_diracCCM_ne_zero :
    bimodLCCM 1 * ringCommutator diracCCM (bimodLCCM (0, 1, 0)) ≠ 0 := by
  rw [oneForm_diracCCM]
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (e10, 0)).1 3 0) h
  simp only [mk4_apply, Module.End.mul_apply, ringCommutator, LinearMap.sub_apply, L,
    LinearMap.mulLeft_apply, piWeak_apply, piColour_apply, yukawaE, LinearMap.add_apply,
    LinearMap.mulLeftRight_apply, LinearMap.zero_apply, add_zero, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four] at h1
  simp [weakMat, e10, e13, e31, e00] at h1

/-! ## §5  The Pati–Salam window algebra: the lemma flips (§10e) -/

/-- `A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ)`. It reduces to `AFinite` under grading and order-one. -/
abbrev APS : Type := Quaternion ℝ × Quaternion ℝ × Matrix (Fin 4) (Fin 4) ℂ

/-- The weak rows under `ℍ_L ⊕ ℍ_R`: `q_L` on `↑L, ↓L`, and `q_R` on `↑R, ↓R`. -/
def weakPSMat (qL qR : Matrix (Fin 2) (Fin 2) ℂ) : HFBlock :=
  !![qL 0 0, qL 0 1, 0, 0;
     qL 1 0, qL 1 1, 0, 0;
     0, 0, qR 0 0, qR 0 1;
     0, 0, qR 1 0, qR 1 1]

/-- The Pati–Salam action on `HFGen`, in CCM's pattern: weak on particles, and `M₄(ℂ)` (the lepton is
the fourth colour) on antiparticles. -/
noncomputable def bimodLPS (a : APS) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) (weakPSMat (quatM2 a.1) (quatM2 a.2.1))) (L (R := ℝ) a.2.2)

/-- The embedding `A_F → A_PS`: `λ ↦ re λ + (im λ)·i ∈ ℍ_R`, and `(λ, m) ↦ blockdiag(λ, m) ∈ M₄(ℂ)`. -/
def embedPS (a : AFinite) : APS := (a.2.1, ⟨a.1.re, a.1.im, 0, 0⟩, colourMat a.1 a.2.2)

/-- `re λ + (im λ)·i` is `diag(λ, λ̄)`, because the tree's `qI = diag(i, −i)`. -/
theorem quatM2_ofComplex (l : ℂ) :
    quatM2 (⟨l.re, l.im, 0, 0⟩ : Quaternion ℝ) = !![l, 0; 0, star l] := by
  rw [quatM2_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [qI, qJ, qK, Complex.ext_iff, Matrix.algebraMap_matrix_apply, Complex.coe_algebraMap]

theorem weakPSMat_reduce (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    weakPSMat q !![l, 0; 0, star l] = weakMat l q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakPSMat, weakMat]

/-- ★ **`A_PS` reduces to `A_F`**: on the embedded `A_F`, the Pati–Salam action is CCM's action. -/
theorem bimodLPS_embedPS (a : AFinite) : bimodLPS (embedPS a) = bimodLCCM a := by
  simp only [bimodLPS, embedPS, bimodLCCM, quatM2_ofComplex, weakPSMat_reduce, piWeak_apply,
    piColour_apply]

/-- On the embedded `A_F`, `T` still commutes (this is `commute_majoranaT_bimodLCCM`, transported). -/
theorem commute_majoranaT_bimodLPS_embedPS (a : AFinite) :
    ringCommutator majoranaT (bimodLPS (embedPS a)) = 0 := by
  rw [bimodLPS_embedPS]; exact commute_majoranaT_bimodLCCM a

noncomputable def e01 : HFBlock := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
noncomputable def e12 : HFBlock := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `[VW]` ★ **The lemma flips on `A_PS`.** At `a = (0, 0, e₀₁)`, where M₄(ℂ) moves colour 1 into the
lepton slot that `ν̄_R` occupies, and `p = (0, e₁₂)`, the commutator `[T, π_PS(a)]` returns `e₂₀` (`ν_R`)
in the first summand. So the commuting of §3 is a property of the **SM reduction**, not of the
carrier. -/
theorem not_commute_majoranaT_bimodLPS : ringCommutator majoranaT (bimodLPS (0, 0, e01)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, e12)).1 2 0) h
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, bimodLPS, majoranaT,
    prodEnd_apply, mk4_apply, majoranaR, majoranaRAdj, L, LinearMap.mulLeft_apply,
    LinearMap.mulLeftRight_apply, LinearMap.zero_apply, map_zero, zero_add, add_zero,
    Prod.fst_sub, Prod.fst_zero, Matrix.sub_apply, Matrix.zero_apply] at h1
  simp [weakPSMat, e20, e01, e12, Matrix.mul_apply, Fin.sum_univ_four] at h1

end Compatibility.NCG
