import CCM.NCG.DoubledKO

/-! # The left-handed lepton sector is a superselection sector under `Γm`

**Measured first** (`FiniteDim_Model_Construction` §10a, 2026-10-03). After the switch to the mixed
grading `Γm`, the windowed KMS certificate missed exactly one direction of `H`, and that direction is
the projector onto the **left-handed lepton** sector of both summands. Numerically it commutes with
the CC-doubled algebra, with **all 76** `Γm`-admissible Dirac operators, with `swapJ` and with `Γm`.
No window built from the triple's own operators (`1`, `H`, `D`, the one-forms `[D, a]`, `J`) sees it;
an operator from outside the triple does. Under the old `gammaGen` it did not commute with `D`, which is
why the shipped model had no such blind direction.

This file proves the centrality for the CC-doubled algebra, `swapJ`, `Γm` and the Lean witness `D`.
"All 76 admissible `D`" stays a measurement: the admissible space is not characterised in Lean.
Combined with `FiniteDim.isEpsKMSOn_conjTwist_mul_iff`, a chemical potential for this sector is
invisible to any windowed KMS certificate on these operators.

Mechanism: `D` is odd for `Γm`, which sends the copy-1 left-handed leptons (`Γm = +1`) to the
copy-2 left-handed leptons (`Γm = −1`). So `D` moves the sector's two halves into each other and never
out of it.

`[G]` **RESOLVED 2026-10-03 as an ARTIFACT (`computations/ncg_lepton_block_audit.py`; build plan
§2e).** `Γm` is correct: it matches CCM's `γ_F` on all 32 states. The sector became superselected
because (a) the model's `D` was off-diagonal only, with the Yukawa (`S`) block zero by ansatz,
(b) the off-diagonal block used the tree's twisted order-one pairing instead of CCM's `(π, π°)`, and
(c) `[D, ℂ_F] = 0` and `JD = DJ` were not imposed. Under the CCM conditions the `S` block is exactly
the Yukawa pattern (`ν_L ↔ ν_R`, `e_L ↔ e_R`, colour-diagonal quarks), which breaks this sector, and
the off-diagonal block is `ν_R ↔ ν̄_R` only. The theorems below remain true, about the old witness.
-/

namespace Compatibility.NCG

open Matrix

/-- Rows of chirality `+1` (left-handed): `diag(1,1,0,0)`. -/
noncomputable def pLH : HFBlock := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The lepton index: `diag(1,0,0,0)`. -/
noncomputable def pLep : HFBlock := !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- **The left-handed lepton sector of both summands.** Copy 1 is `x ↦ pLH x pLep` (chirality from the
left, lepton from the right); copy 2 is `x ↦ pLep x pLH` (sides swapped, as in the CC double). -/
noncomputable def lhLeptonSector : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) pLH * R_op (R := ℝ) pLep) (R_op (R := ℝ) pLH * L (R := ℝ) pLep)

theorem pLH_comm_weakMat (lam : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    pLH * weakMat lam q = weakMat lam q * pLH := by
  rw [pLH, weakMat]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem pLep_comm_colourMat (lam : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    pLep * colourMat lam m = colourMat lam m * pLep := by
  rw [pLep, colourMat]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem pLH_conjTranspose : pLHᴴ = pLH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLH, Matrix.conjTranspose_apply]

theorem pLep_conjTranspose : pLepᴴ = pLep := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLep, Matrix.conjTranspose_apply]

theorem pLH_comm_chirality : pLH * chiralityMatrix = chiralityMatrix * pLH := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLH, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem pLH_mul_e00 : pLH * e00 = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLH, e00, Matrix.mul_apply, Fin.sum_univ_succ]
theorem e00_mul_pLH : e00 * pLH = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLH, e00, Matrix.mul_apply, Fin.sum_univ_succ]
theorem pLep_mul_e00 : pLep * e00 = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLep, e00, Matrix.mul_apply, Fin.sum_univ_succ]
theorem e00_mul_pLep : e00 * pLep = e00 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pLep, e00, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Central for the weak (left) action of the CC double. -/
theorem commute_lhLeptonSector_bimodLOpp (a : AFinite) :
    Commute lhLeptonSector (bimodLOpp piWeak a) := by
  have hw := pLH_comm_weakMat a.1 (quatM2 a.2.1)
  refine commute_prodEnd (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · show pLH * (piWeak a * x * pLep) = piWeak a * (pLH * (x * pLep))
    rw [piWeak_apply, ← mul_assoc, ← mul_assoc, hw, mul_assoc, mul_assoc]
  · show pLep * (x * piWeak a) * pLH = pLep * x * pLH * piWeak a
    rw [piWeak_apply, mul_assoc, mul_assoc, ← hw, ← mul_assoc, ← mul_assoc]

/-- Central for the colour (right) action of the CC double. -/
theorem commute_lhLeptonSector_bimodROpp (b : AFinite) :
    Commute lhLeptonSector (bimodROpp piColour b) := by
  have hc := pLep_comm_colourMat b.1 b.2.2
  refine commute_prodEnd (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · show pLH * (x * piColour b * pLep) = pLH * (x * pLep) * piColour b
    rw [piColour_apply, mul_assoc x, ← hc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  · show pLep * (piColour b * x) * pLH = piColour b * (pLep * x * pLH)
    rw [piColour_apply, ← mul_assoc, hc, mul_assoc, mul_assoc, mul_assoc]

/-- Commutes with the real structure `swapJ`, since `pLH`, `pLep` are Hermitian. -/
theorem commute_lhLeptonSector_swapJ : Commute lhLeptonSector swapJ := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · show pLH * ((p.2)ᴴ * pLep) = (pLep * p.2 * pLH)ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pLH_conjTranspose, pLep_conjTranspose]
  · show pLep * (p.1)ᴴ * pLH = (pLH * (p.1 * pLep))ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, pLH_conjTranspose, pLep_conjTranspose,
      mul_assoc]

/-- Commutes with the grading `Γm`. -/
theorem commute_lhLeptonSector_gammaMixGen : Commute lhLeptonSector gammaMixGen := by
  refine commute_prodEnd (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · show pLH * (chiralityMatrix * x * pLep) = chiralityMatrix * (pLH * (x * pLep))
    rw [← mul_assoc, ← mul_assoc, pLH_comm_chirality, mul_assoc, mul_assoc]
  · show pLep * (x * -chiralityMatrix) * pLH = pLep * x * pLH * -chiralityMatrix
    rw [Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, mul_assoc, mul_assoc,
      mul_assoc, mul_assoc, ← pLH_comm_chirality]

theorem pLH_mul_e00_mul (X : HFBlock) : pLH * (e00 * X) = e00 * X := by rw [← mul_assoc, pLH_mul_e00]
theorem pLep_mul_e00_mul (X : HFBlock) : pLep * (e00 * X) = e00 * X := by rw [← mul_assoc, pLep_mul_e00]
theorem e00_mul_pLH_mul (X : HFBlock) : e00 * (pLH * X) = e00 * X := by rw [← mul_assoc, e00_mul_pLH]
theorem e00_mul_pLep_mul (X : HFBlock) : e00 * (pLep * X) = e00 * X := by rw [← mul_assoc, e00_mul_pLep]

/-- Commutes with the Lean Dirac witness `mk4 0 Y Y 0`. Both sides reduce to `e₀₀ x e₀₀` because
`pLH` and `pLep` both fix `e₀₀` from either side. -/
theorem commute_lhLeptonSector_majoranaLH :
    Commute lhLeptonSector (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [lhLeptonSector, prodEnd_apply, L, R_op, mk4_apply, majoranaLH_offDiag_apply, mul_assoc,
      pLH_mul_e00_mul, pLep_mul_e00_mul, e00_mul_pLH_mul, e00_mul_pLep_mul, e00_mul_pLH, e00_mul_pLep,
      pLH_mul_e00, pLep_mul_e00]

/-- `[VW]` **A nontrivial charge.** `P` is not a scalar: at `(1, 0)` it returns `(e₀₀, 0)`, whose
`(1,1)` entry is `0` while its `(0,0)` entry is `1`. -/
theorem lhLeptonSector_not_scalar (c : ℝ) : lhLeptonSector ≠ c • 1 := by
  intro h
  have h0 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).1 0 0) h
  have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).1 1 1) h
  simp [lhLeptonSector, prodEnd_apply, L, R_op, pLH, pLep] at h0 h1
  rw [← h1] at h0
  norm_num at h0

/-- ★★ **The left-handed lepton sector is central for the whole real spectral triple** on the
witness: the CC-doubled algebra, the real structure, the grading `Γm`, and the Dirac operator.
With `FiniteDim.isEpsKMSOn_conjTwist_mul_iff` this makes its chemical potential invisible to every
windowed KMS certificate built from these operators. -/
theorem lhLeptonSector_central :
    (∀ a, Commute lhLeptonSector (bimodLOpp piWeak a))
    ∧ (∀ b, Commute lhLeptonSector (bimodROpp piColour b))
    ∧ Commute lhLeptonSector swapJ
    ∧ Commute lhLeptonSector gammaMixGen
    ∧ Commute lhLeptonSector (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) :=
  ⟨commute_lhLeptonSector_bimodLOpp, commute_lhLeptonSector_bimodROpp, commute_lhLeptonSector_swapJ,
    commute_lhLeptonSector_gammaMixGen, commute_lhLeptonSector_majoranaLH⟩


/-! ## Deprecated names (renamed 2026-10-03)

The witness is the forbidden `ν_L ↔ ν̄_L` term, not a Yukawa (`FiniteDim_Model_Construction` §2e). The old names stay as aliases so nothing downstream breaks. -/

@[deprecated commute_lhLeptonSector_majoranaLH (since := "2026-10-03")] alias commute_lhLeptonSector_yukawa := commute_lhLeptonSector_majoranaLH

end Compatibility.NCG
