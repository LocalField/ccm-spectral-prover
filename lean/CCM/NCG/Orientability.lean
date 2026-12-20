import CCM.NCG.Krajewski

/-!
# Orientability of the finite geometry `F`, one generation

**The axiom.** A real spectral triple of metric dimension `n` is orientable if the grading is `π_D(c)` for a Hochschild
`n`-cycle `c` with coefficients in `A ⊗ A°` (Connes; for finite triples Krajewski, hep-th/9701081, and Paschke–Sitarz
impose it; Ćaćić, arXiv:0902.2068, generalises the structure theory to drop it). For a finite triple `n = 0`. Every
0-chain is a cycle and `π_D` of a 0-chain does not involve `D`, so the condition is that the grading lies in the span
of `π(a) π°(b)`. Here the span is taken over `ℂ`, which makes non-orientability the stronger statement.

**Prediction (written before this file):** it fails, and only at `ν_R` / `ν̄_R`. These two lines have the same
bimodule type (`π` acts on both by `λ`, `π°` by `λ`), so every `π(a) π°(b)` is the same scalar on both, while `Γm` is
`−1` on `ν_R` and `+1` on `ν̄_R`. This is the same coincidence that lets the Majorana edge `ν_R – ν̄_R` exist
(`Krajewski.lean`). Consistent with Stephan, hep-th/0610097 (abstract read 12-19: in KO-dimension 6 orientability fails,
and in his extension only the right-handed-neutrino sub-representation is not orientable).

* `bimodLR_vNuR`, `bimodLR_wNuRbar`: `π(a) π°(b)` is `a_ℂ · b_ℂ` on both lines.
* ★ `not_isOrientable0_gammaMixGen`: `Γm` is not in the `ℂ`-span of `π(A_F) π°(A_F)`.
* ★ `isOrientable0_gammaFlip` (localisation, and the vacuity witness for the condition): `Γm` with the sign of the `ν̄_R`
  line flipped *is* in the span, by an explicit 8-term 0-cycle. So the obstruction is exactly the Majorana pair.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The condition -/

/-- Orientability in metric dimension 0: `G = Σ cᵢ π(aᵢ) π°(bᵢ)` for some finite family. -/
def IsOrientable0 (G : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (a b : Fin n → AFinite),
    ∀ p, G p = ∑ i, c i • bimodLCCM (a i) (bimodRCCM (b i) p)

theorem bimodLR_apply (a b : AFinite) (p : HFGen) :
    bimodLCCM a (bimodRCCM b p) = (piWeak a * (p.1 * piColour b), piColour a * (p.2 * piWeak b)) := by
  simp [bimodLCCM, bimodRCCM, L, R_op]

/-! ## §2  The Majorana pair has one bimodule type -/

theorem bimodLR_vNuR (a b : AFinite) : bimodLCCM a (bimodRCCM b vNuR) = (a.1 * b.1) • vNuR := by
  rw [bimodLR_apply]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, weakMat, colourMat, Matrix.mul_apply, Fin.sum_univ_four, single_apply]

theorem bimodLR_wNuRbar (a b : AFinite) : bimodLCCM a (bimodRCCM b wNuRbar) = (a.1 * b.1) • wNuRbar := by
  rw [bimodLR_apply]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [wNuRbar, weakMat, colourMat, Matrix.mul_apply, Fin.sum_univ_four, single_apply]

theorem gammaMixGen_vNuR : gammaMixGen vNuR = (-1 : ℂ) • vNuR := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gammaMixGen, gammaF, L, R_op, chiralityMatrix, vNuR, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, single_apply]

theorem gammaMixGen_wNuRbar : gammaMixGen wNuRbar = (1 : ℂ) • wNuRbar := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gammaMixGen, gammaF, L, R_op, chiralityMatrix, wNuRbar, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, single_apply]

/-! ## §3  `Γm` is not orientable -/

/-- ★ **`F` is not orientable**: `Γm` is not in the `ℂ`-span of `π(A_F) π°(A_F)`. -/
theorem not_isOrientable0_gammaMixGen : ¬ IsOrientable0 gammaMixGen := by
  rintro ⟨n, c, a, b, h⟩
  set s : ℂ := ∑ i, c i * ((a i).1 * (b i).1)
  have h1 : gammaMixGen vNuR = s • vNuR := by
    rw [h]; simp only [bimodLR_vNuR, smul_smul, ← Finset.sum_smul, s]
  have h2 : gammaMixGen wNuRbar = s • wNuRbar := by
    rw [h]; simp only [bimodLR_wNuRbar, smul_smul, ← Finset.sum_smul, s]
  rw [gammaMixGen_vNuR] at h1
  rw [gammaMixGen_wNuRbar] at h2
  have e1 := congrArg (fun p : HFGen => p.1 2 0) h1
  have e2 := congrArg (fun p : HFGen => p.2 0 2) h2
  simp [vNuR, wNuRbar] at e1 e2
  rw [← e2] at e1
  norm_num at e1

/-! ## §4  Localisation: flip the `ν̄_R` sign and it is orientable -/

/-- `Γm` with the sign of the `ν̄_R` line flipped (`nodePbar 2` is the projection onto that line). -/
noncomputable def gammaFlip : HFGen →ₗ[ℝ] HFGen := gammaMixGen - (2 : ℝ) • nodePbar 2

/-- The 8-term 0-cycle: `π(ℍ) − π°(ℍ) − π(ℂ)π°(M₃) + π(M₃)π°(ℂ)` on the doublets and quarks, then the `e_R / ē_R`
sign `(π(i)π°(1) − π(1)π°(i))/(2i)` and `−(π(1)π°(1) − π(i)π°(i))/2` on the `(λ, λ)` pair. -/
noncomputable def flipCoeff : Fin 8 → ℂ := ![1, -1, -1, 1, -Complex.I / 2, Complex.I / 2, -1 / 2, 1 / 2]
noncomputable def flipA : Fin 8 → AFinite :=
  ![(0, 1, 0), 1, (1, 0, 0), (0, 0, 1), (Complex.I, 0, 0), (1, 0, 0), (1, 0, 0), (Complex.I, 0, 0)]
noncomputable def flipB : Fin 8 → AFinite :=
  ![1, (0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 0, 0), (Complex.I, 0, 0), (1, 0, 0), (Complex.I, 0, 0)]

/-! Diagonal forms of the images used. -/

theorem pW_H : piWeak (0, 1, 0) = diagonal ![1, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat]
theorem pW_1 : piWeak (1, 0, 0) = diagonal ![0, 0, 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat]
theorem pW_I : piWeak (Complex.I, 0, 0) = diagonal ![0, 0, Complex.I, -Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat, Complex.conj_I]
theorem pW_M : piWeak (0, 0, 1) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat]
theorem pC_H : piColour (0, 1, 0) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat]
theorem pC_1 : piColour (1, 0, 0) = diagonal ![1, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat]
theorem pC_I : piColour (Complex.I, 0, 0) = diagonal ![Complex.I, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat]
theorem pC_M : piColour (0, 0, 1) = diagonal ![0, 1, 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, Matrix.one_apply]
theorem chi_diag : chiralityMatrix = diagonal ![1, 1, -1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix]

/-- The cycle, written out. -/
theorem gammaFlip_eq (p : HFGen) : gammaFlip p =
    (1 : ℂ) • bimodLCCM (0, 1, 0) (bimodRCCM 1 p) + (-1 : ℂ) • bimodLCCM 1 (bimodRCCM (0, 1, 0) p)
    + (-1 : ℂ) • bimodLCCM (1, 0, 0) (bimodRCCM (0, 0, 1) p) + (1 : ℂ) • bimodLCCM (0, 0, 1) (bimodRCCM (1, 0, 0) p)
    + (-Complex.I / 2) • bimodLCCM (Complex.I, 0, 0) (bimodRCCM (1, 0, 0) p)
    + (Complex.I / 2) • bimodLCCM (1, 0, 0) (bimodRCCM (Complex.I, 0, 0) p)
    + (-1 / 2 : ℂ) • bimodLCCM (1, 0, 0) (bimodRCCM (1, 0, 0) p)
    + (1 / 2 : ℂ) • bimodLCCM (Complex.I, 0, 0) (bimodRCCM (Complex.I, 0, 0) p) := by
  obtain ⟨x, y⟩ := p
  simp only [bimodLR_apply, map_one, pW_H, pW_1, pW_I, pW_M, pC_H, pC_1, pC_I, pC_M]
  refine Prod.ext ?_ ?_ <;> ext i j
  · simp only [gammaFlip, LinearMap.sub_apply, LinearMap.smul_apply, gammaMixGen, gammaF, prodEnd_apply, L,
      LinearMap.mulLeft_apply, nodePbar_apply, Prod.fst_sub, Prod.smul_fst, Prod.fst_add, chi_diag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp only [gammaFlip, LinearMap.sub_apply, LinearMap.smul_apply, gammaMixGen, prodEnd_apply, R_op,
      LinearMap.mulRight_apply, nodePbar_apply, Prod.snd_sub, Prod.smul_snd, Prod.snd_add, chi_diag,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_apply, hadamard_nodeMaskH_apply,
      ← diagonal_neg]
    fin_cases i <;> fin_cases j <;> simp [node] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- ★ **Localisation / vacuity witness**: `gammaFlip` is orientable, by the explicit cycle above. -/
theorem isOrientable0_gammaFlip : IsOrientable0 gammaFlip := by
  refine ⟨8, flipCoeff, flipA, flipB, fun p => ?_⟩
  rw [gammaFlip_eq, Fin.sum_univ_eight]
  rfl

end Compatibility.NCG
