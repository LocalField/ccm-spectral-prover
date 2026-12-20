import CCM.NCG.OrderOneCCM

/-!
# The CCM Dirac family `D(Y)`, `Y ∈ ℂ⁵ ≅ ℝ¹⁰`

Harness step 0 (`harness/README.md`). Until now only one point of the admissible space, `diracCCM`
(`Y_e = Y_R = 1`), was a Lean object, and the space itself lived in
`computations/ncg_ccm_dirac_space.py`. This file defines the whole family `diracY Y` and proves the
CCM condition set for every `Y`.

**Coordinates** (match the authority's basis `A[0..7]`, `B[0..1]`):
`Y = (ν, e, u, d, R)`, one complex coupling each. Rows of a block are `↑L, ↓L, ↑R, ↓R`; columns are
`lepton, colour 1–3`.
* `ν`: `ν_L ↔ ν_R` (rows 0 ↔ 2, lepton column), `e`: `e_L ↔ e_R` (rows 1 ↔ 3, lepton column);
* `u`, `d`: the same row pairs on the three colour columns, with one coupling for all colours
  (right factor `ePc`, the colour projector): colour-diagonal and colour-universal;
* `R`: the `ν_R` Majorana term, antiparticle `ν̄_R` → particle `ν_R` (`e₂₀ · e₂₀`), with its adjoint.

Each copy-1 term `x ↦ c M x N` determines its copy-2 partner `y ↦ c̄ Nᴴ y Mᴴ` (`JD = DJ` forces
`S̄(y) = (S(yᴴ))ᴴ`), and self-adjointness pairs `c M` with `c̄ Mᴴ`.

`diracY_diracCCM`: at `Y = (0, 1, 0, 0, 1)` this is `diracCCM`, verbatim.

**Main result** `isCCMDirac_diracY`: every `diracY Y` satisfies the full CCM condition set `IsCCMDirac`
(the six conditions the authority checks). Self-adjointness, `ℂ`-linearity and `[D, π(ℂ_F)] = 0` had no
Lean statement before, not even for `diracCCM` (`isCCMDirac_diracCCM` now covers it).

**What is proved and what is computed.** Proved: family ⊆ condition set. `[computed]` The other
inclusion: the authority finds the condition set exactly 10-dimensional, and the 10 generators of this
family span the model's stored basis (`admissible_basis_ccm.npz`; ranks 10, 10, combined 10). The
characterisation "every admissible `D` is some `diracY Y`" is therefore an exact computation, not yet a
Lean theorem.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Couplings, matrix units, terms -/

/-- The five complex CCM couplings of one generation: `ℂ⁵ ≅ ℝ¹⁰`. -/
structure Yukawa where
  nu : ℂ
  e : ℂ
  u : ℂ
  d : ℂ
  R : ℂ

/-- Colour projector: the three colour columns. -/
noncomputable def ePc : HFBlock := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem ePc_conjTranspose : ePcᴴ = ePc := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc, Matrix.conjTranspose_apply]

theorem chi_e02 : chiralityMatrix * e02 = e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, e02, Matrix.mul_apply, Fin.sum_univ_four]

theorem e20_chi : e20 * chiralityMatrix = e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, e20, Matrix.mul_apply, Fin.sum_univ_four]

theorem chi_e02_mul (X : HFBlock) : chiralityMatrix * (e02 * X) = e02 * X := by
  rw [← mul_assoc, chi_e02]

theorem e20_chi_mul (X : HFBlock) : e20 * (chiralityMatrix * X) = e20 * X := by
  rw [← mul_assoc, e20_chi]

/-- One term `x ↦ c • (M x N)`, as an `ℝ`-linear map. -/
noncomputable def term (c : ℂ) (M N : HFBlock) : HFBlock →ₗ[ℝ] HFBlock :=
  LinearMap.mulLeftRight ℝ (c • M, N)

@[simp] theorem term_apply (c : ℂ) (M N x : HFBlock) : term c M N x = c • (M * x * N) := by
  simp [term, LinearMap.mulLeftRight_apply]

/-- Copy-1 Yukawa block `S`. -/
noncomputable def yukS (Y : Yukawa) : HFBlock →ₗ[ℝ] HFBlock :=
  term Y.nu e02 e00 + term (star Y.nu) e20 e00 + term Y.e e13 e00 + term (star Y.e) e31 e00 +
  term Y.u e02 ePc + term (star Y.u) e20 ePc + term Y.d e13 ePc + term (star Y.d) e31 ePc

/-- Copy-2 Yukawa block `S̄(y) = (S(yᴴ))ᴴ`. -/
noncomputable def yukSbar (Y : Yukawa) : HFBlock →ₗ[ℝ] HFBlock :=
  term (star Y.nu) e00 e20 + term Y.nu e00 e02 + term (star Y.e) e00 e31 + term Y.e e00 e13 +
  term (star Y.u) ePc e20 + term Y.u ePc e02 + term (star Y.d) ePc e31 + term Y.d ePc e13

/-- Majorana block, antiparticle → particle. -/
noncomputable def majT (Y : Yukawa) : HFBlock →ₗ[ℝ] HFBlock := term Y.R e20 e20

/-- Its adjoint, particle → antiparticle. -/
noncomputable def majTadj (Y : Yukawa) : HFBlock →ₗ[ℝ] HFBlock := term (star Y.R) e02 e02

/-- **The CCM Dirac family** `D(Y) = [[S, T], [T*, S̄]]` on `HFGen`. -/
noncomputable def diracY (Y : Yukawa) : HFGen →ₗ[ℝ] HFGen :=
  mk4 (yukS Y) (majT Y) (majTadj Y) (yukSbar Y)

theorem diracY_apply (Y : Yukawa) (p : HFGen) : diracY Y p =
    (Y.nu • (e02 * p.1 * e00) + star Y.nu • (e20 * p.1 * e00) + Y.e • (e13 * p.1 * e00) +
        star Y.e • (e31 * p.1 * e00) + Y.u • (e02 * p.1 * ePc) + star Y.u • (e20 * p.1 * ePc) +
        Y.d • (e13 * p.1 * ePc) + star Y.d • (e31 * p.1 * ePc) + Y.R • (e20 * p.2 * e20),
     star Y.R • (e02 * p.1 * e02) +
       (star Y.nu • (e00 * p.2 * e20) + Y.nu • (e00 * p.2 * e02) + star Y.e • (e00 * p.2 * e31) +
        Y.e • (e00 * p.2 * e13) + star Y.u • (ePc * p.2 * e20) + Y.u • (ePc * p.2 * e02) +
        star Y.d • (ePc * p.2 * e31) + Y.d • (ePc * p.2 * e13))) := by
  simp [diracY, yukS, yukSbar, majT, majTadj, mk4_apply]

/-- **Consistency with the existing point**: `D(0, 1, 0, 0, 1) = diracCCM`. -/
theorem diracY_diracCCM : diracY ⟨0, 1, 0, 0, 1⟩ = diracCCM := by
  refine LinearMap.ext fun p => ?_
  rw [diracY_apply, diracCCM_apply]
  simp

/-! ## §2  `JD = DJ`, oddness for `Γm`, `ℂ`-linearity -/

theorem swapJ_diracY (Y : Yukawa) : swapJ * diracY Y = diracY Y * swapJ := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [Module.End.mul_apply, diracY_apply, swapJ_apply, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, e00_conjTranspose, ePc_conjTranspose,
      e13_conjTranspose, e31_conjTranspose, e20_conjTranspose, e02_conjTranspose, star_star,
      mul_assoc] <;> abel

theorem isOddFor_gammaMixGen_diracY (Y : Yukawa) : IsOddFor gammaMixGen (diracY Y) := by
  unfold IsOddFor
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, gammaMixGen_apply, diracY_apply, mul_add, add_mul,
      mul_assoc, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg,
      chi_e13_mul, chi_e31_mul, chi_e20_mul, chi_e02_mul, e13_chi_mul, e31_chi_mul, e02_chi_mul,
      e20_chi_mul, chi_e13, chi_e31, chi_e20, chi_e02, e13_chi, e31_chi, e02_chi, e20_chi] <;>
    abel

/-- `ℂ`-linearity: `D` commutes with multiplication by `i` on both copies. -/
def IsCLinearGen (D : HFGen →ₗ[ℝ] HFGen) : Prop := ∀ p : HFGen, D (Complex.I • p) = Complex.I • D p

theorem isCLinearGen_diracY (Y : Yukawa) : IsCLinearGen (diracY Y) := by
  intro p
  simp only [diracY_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_comm Complex.I]

/-! ## §3  Self-adjointness (the authority's `D = Dᵀ` in real coordinates) -/

theorem frobPair_add_left (a b c : HFBlock) : frobPair (a + b) c = frobPair a c + frobPair b c := by
  simp [frobPair, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]

theorem frobPair_add_right (a b c : HFBlock) : frobPair a (b + c) = frobPair a b + frobPair a c := by
  simp [frobPair, Matrix.mul_add, Matrix.trace_add]

theorem frobPair_smul_right (z : ℂ) (a b : HFBlock) : frobPair a (z • b) = z * frobPair a b := by
  simp [frobPair, Matrix.trace_smul, smul_eq_mul]

/-- Moving a two-sided multiplication across the Frobenius pairing. -/
theorem frobPair_mulLR (M N x y : HFBlock) : frobPair (M * x * N) y = frobPair x (Mᴴ * y * Nᴴ) := by
  simp only [frobPair, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- `D(Y)` is symmetric for the complex pairing `frobPairGen` (stronger than the real statement). -/
theorem frobPairGen_diracY (Y : Yukawa) (p q : HFGen) :
    frobPairGen (diracY Y p) q = frobPairGen p (diracY Y q) := by
  simp only [frobPairGen, diracY_apply, frobPair_add_left, frobPair_add_right, frobPair_smul_left,
    frobPair_smul_right, frobPair_mulLR, e00_conjTranspose, ePc_conjTranspose, e13_conjTranspose,
    e31_conjTranspose, e20_conjTranspose, e02_conjTranspose]
  simp only [Complex.star_def, Complex.conj_conj]
  ring

/-- Self-adjointness as the authority states it: `D = Dᵀ` in real coordinates, i.e. symmetric for the
real part of the Frobenius pairing. -/
def IsSelfAdjointGen (D : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∀ p q : HFGen, (frobPairGen (D p) q).re = (frobPairGen p (D q)).re

theorem isSelfAdjointGen_diracY (Y : Yukawa) : IsSelfAdjointGen (diracY Y) := fun p q => by
  rw [frobPairGen_diracY]

/-! ## §4  `[D, π(ℂ_F)] = 0` -/

/-- The weak-index matrix of `λ ∈ ℂ_F`: `weakMat λ (diag(λ, λ̄)) = diag(λ, λ̄, λ, λ̄)`. -/
noncomputable def weakCF (l : ℂ) : HFBlock := weakMat l !![l, 0; 0, star l]

/-- CCM's `ℂ_F ⊂ A_F`, `λ ↦ (λ, λ, 0)`, acting as the authority's `lam_mats`: left multiplication by
`weakCF λ` on particles and by `colourMat λ 0` on antiparticles. -/
noncomputable def piCF (l : ℂ) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) (weakCF l)) (L (R := ℝ) (colourMat l 0))

section CF
variable (l : ℂ) (X : HFBlock)

theorem weakCF_mul_e02 : weakCF l * (e02 * X) = l • (e02 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e02, Matrix.mul_apply, Fin.sum_univ_four]
theorem e02_mul_weakCF : e02 * (weakCF l * X) = l • (e02 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e02, Matrix.mul_apply, Fin.sum_univ_four]
theorem weakCF_mul_e20 : weakCF l * (e20 * X) = l • (e20 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e20, Matrix.mul_apply, Fin.sum_univ_four]
theorem e20_mul_weakCF : e20 * (weakCF l * X) = l • (e20 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e20, Matrix.mul_apply, Fin.sum_univ_four]
theorem weakCF_mul_e13 : weakCF l * (e13 * X) = star l • (e13 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e13, Matrix.mul_apply, Fin.sum_univ_four]
theorem e13_mul_weakCF : e13 * (weakCF l * X) = star l • (e13 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e13, Matrix.mul_apply, Fin.sum_univ_four]
theorem weakCF_mul_e31 : weakCF l * (e31 * X) = star l • (e31 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e31, Matrix.mul_apply, Fin.sum_univ_four]
theorem e31_mul_weakCF : e31 * (weakCF l * X) = star l • (e31 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [weakCF, weakMat, e31, Matrix.mul_apply, Fin.sum_univ_four]
theorem colourCF_mul_e00 : colourMat l 0 * (e00 * X) = l • (e00 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, e00, Matrix.mul_apply, Fin.sum_univ_four]
theorem e00_mul_colourCF : e00 * (colourMat l 0 * X) = l • (e00 * X) := by
  rw [← mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, e00, Matrix.mul_apply, Fin.sum_univ_four]
theorem colourCF_mul_ePc : colourMat l 0 * (ePc * X) = 0 := by
  rw [← mul_assoc]
  have : colourMat l 0 * ePc = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, ePc, Matrix.mul_apply, Fin.sum_univ_four]
  rw [this, Matrix.zero_mul]
theorem ePc_mul_colourCF : ePc * (colourMat l 0 * X) = 0 := by
  rw [← mul_assoc]
  have : ePc * colourMat l 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, ePc, Matrix.mul_apply, Fin.sum_univ_four]
  rw [this, Matrix.zero_mul]
theorem e20_mul_colourCF : e20 * (colourMat l 0 * X) = l • (e20 * X) := by
  rw [← mul_assoc, e20_mul_colourMat, Matrix.smul_mul]
theorem colourCF_mul_e02 : colourMat l 0 * (e02 * X) = l • (e02 * X) := by
  rw [← mul_assoc, colourMat_mul_e02, Matrix.smul_mul]

end CF

/-- ★ **`[D(Y), π(ℂ_F)] = 0`** for every `Y` and every `λ ∈ ℂ`. -/
theorem commute_piCF_diracY (Y : Yukawa) (l : ℂ) : diracY Y * piCF l = piCF l * diracY Y := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [Module.End.mul_apply, diracY_apply, piCF, prodEnd_apply, L, LinearMap.mulLeft_apply,
      mul_add, Matrix.mul_smul, mul_assoc, weakCF_mul_e02, e02_mul_weakCF, weakCF_mul_e20,
      e20_mul_weakCF, weakCF_mul_e13, e13_mul_weakCF, weakCF_mul_e31, e31_mul_weakCF,
      colourCF_mul_e00, e00_mul_colourCF, colourCF_mul_ePc, ePc_mul_colourCF, e20_mul_colourCF,
      colourCF_mul_e02, Matrix.smul_mul, Matrix.zero_mul, smul_smul, smul_zero, add_zero]

/-! ## §5  Order-one for CCM's pairing -/

/-- The Yukawa part `[[S, 0], [0, S̄]]` and the Majorana part `[[0, T], [T*, 0]]`. -/
noncomputable def yukY (Y : Yukawa) : HFGen →ₗ[ℝ] HFGen := mk4 (yukS Y) 0 0 (yukSbar Y)
noncomputable def majY (Y : Yukawa) : HFGen →ₗ[ℝ] HFGen := mk4 0 (majT Y) (majTadj Y) 0

theorem diracY_eq_add (Y : Yukawa) : diracY Y = yukY Y + majY Y := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · simp [diracY, yukY, majY, mk4_apply]
  · simp [diracY, yukY, majY, mk4_apply]; abel

theorem e20_mul_colourMat_mul (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (X : HFBlock) :
    e20 * (colourMat l m * X) = l • (e20 * X) := by
  rw [← mul_assoc, e20_mul_colourMat, Matrix.smul_mul]
theorem weakMat_mul_e20_mul (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (X : HFBlock) :
    weakMat l q * (e20 * X) = l • (e20 * X) := by
  rw [← mul_assoc, weakMat_mul_e20, Matrix.smul_mul]
theorem e02_mul_weakMat_mul (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (X : HFBlock) :
    e02 * (weakMat l q * X) = l • (e02 * X) := by
  rw [← mul_assoc, e02_mul_weakMat, Matrix.smul_mul]
theorem colourMat_mul_e02_mul (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (X : HFBlock) :
    colourMat l m * (e02 * X) = l • (e02 * X) := by
  rw [← mul_assoc, colourMat_mul_e02, Matrix.smul_mul]

/-- `[T(Y), π(a)] = 0` for every `a`: the Majorana part never feels the algebra. -/
theorem commute_majY_bimodLCCM (Y : Yukawa) (a : AFinite) : ringCommutator (majY Y) (bimodLCCM a) = 0 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, majY, mk4_apply, bimodLCCM,
      prodEnd_apply, L, LinearMap.mulLeft_apply, piWeak_apply, piColour_apply, majT, majTadj, term_apply,
      LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, mul_assoc, e20_mul_colourMat_mul, weakMat_mul_e20_mul,
      e02_mul_weakMat_mul, colourMat_mul_e02_mul, smul_smul, mul_comm Y.R, mul_comm (star Y.R), sub_self]

theorem ePc_mul_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    ePc * colourMat l m = colourMat l m * ePc := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem ePc_mul_colourMat_mul (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (X : HFBlock) :
    ePc * (colourMat l m * X) = colourMat l m * (ePc * X) := by
  rw [← mul_assoc, ePc_mul_colourMat, mul_assoc]

/-- The Yukawa part is order-one: its right factors (`e₀₀`, `ePc`) commute with every colour matrix. -/
theorem isOrderOneCCM_yukY (Y : Yukawa) : IsOrderOneCCM (yukY Y) := by
  intro a b
  refine LinearMap.ext fun p => ?_
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, yukY, mk4_apply, bimodLCCM,
    bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, piWeak_apply,
    piColour_apply, yukS, yukSbar, term_apply, LinearMap.add_apply, LinearMap.zero_apply, add_zero,
    zero_add]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_zero, mul_add, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc, e00_mul_colourMat, ePc_mul_colourMat]
    abel
  · simp only [Prod.snd_sub, Prod.snd_zero, mul_add, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc, e00_mul_colourMat_mul, ePc_mul_colourMat_mul]
    abel

/-- ★ **`IsOrderOneCCM (diracY Y)`** for every `Y`. -/
theorem isOrderOneCCM_diracY (Y : Yukawa) : IsOrderOneCCM (diracY Y) := by
  intro a b
  have hT := commute_majY_bimodLCCM Y a
  have h : ringCommutator (diracY Y) (bimodLCCM a) = ringCommutator (yukY Y) (bimodLCCM a) := by
    rw [ringCommutator, sub_eq_zero] at hT
    rw [diracY_eq_add, ringCommutator, ringCommutator, add_mul, mul_add, hT]
    abel
  rw [h]
  exact isOrderOneCCM_yukY Y a b

/-! ## §6  The full condition set -/

/-- **The CCM condition set**, exactly the six conditions the authority checks
(`ncg_ccm_dirac_space.check_full`): self-adjoint, `ℂ`-linear, odd for `Γm`, `JD = DJ`,
`[D, π(ℂ_F)] = 0`, and order-one for CCM's pairing. -/
structure IsCCMDirac (D : HFGen →ₗ[ℝ] HFGen) : Prop where
  selfAdjoint : IsSelfAdjointGen D
  cLinear : IsCLinearGen D
  odd : IsOddFor gammaMixGen D
  realStructure : swapJ * D = D * swapJ
  commuteCF : ∀ l : ℂ, D * piCF l = piCF l * D
  orderOne : IsOrderOneCCM D

/-- ★★ **Every member of the family satisfies the full CCM condition set.** So a trained `θ ∈ ℝ¹⁰`
yields a CCM Dirac operator by theorem, not by measurement. -/
theorem isCCMDirac_diracY (Y : Yukawa) : IsCCMDirac (diracY Y) where
  selfAdjoint := isSelfAdjointGen_diracY Y
  cLinear := isCLinearGen_diracY Y
  odd := isOddFor_gammaMixGen_diracY Y
  realStructure := swapJ_diracY Y
  commuteCF := commute_piCF_diracY Y
  orderOne := isOrderOneCCM_diracY Y

/-- The three conditions `CCMDirac.lean` had not stated for `diracCCM` follow too. -/
theorem isCCMDirac_diracCCM : IsCCMDirac diracCCM := diracY_diracCCM ▸ isCCMDirac_diracY ⟨0, 1, 0, 0, 1⟩

/-- `[VW]` The set is not vacuous: the old witness `ν_L ↔ ν̄_L` fails it (it fails order-one). -/
theorem not_isCCMDirac_majoranaLH : ¬ IsCCMDirac (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0) :=
  fun h => not_isOrderOneCCM_majoranaLH h.orderOne

/-! ## §7  The model's coordinates -/

/-- The model's coordinates `θ ∈ ℝ¹⁰` (`model/spectral/admissible_basis_ccm.npz`, ordered `ν, u, e, d, R`)
as couplings. `[computed]` The model's basis is exactly this signed permutation of the Lean generators
(`harness/theta_to_Y.json`, residual `2e-16`): `Y_f = θ_{2k+1} − i θ_{2k}` for the Yukawas,
`Y_R = θ₉ + i θ₈`. -/
def yukawaOfTheta (θ : Fin 10 → ℝ) : Yukawa :=
  ⟨⟨θ 1, -θ 0⟩, ⟨θ 5, -θ 4⟩, ⟨θ 3, -θ 2⟩, ⟨θ 7, -θ 6⟩, ⟨θ 9, θ 8⟩⟩

/-- ★ **Every point the model can train to is a CCM Dirac operator.** -/
theorem isCCMDirac_theta (θ : Fin 10 → ℝ) : IsCCMDirac (diracY (yukawaOfTheta θ)) :=
  isCCMDirac_diracY _

end Compatibility.NCG
