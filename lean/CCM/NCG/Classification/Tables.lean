import CCM.NCG.Classification.Structure

/-! GENERATED: do not edit. The generator script is not part of this repository; the kernel checks the result. -/

set_option linter.unusedSimpArgs false

namespace Compatibility.NCG

open Matrix

@[simp] theorem cRow_0 : cRow 0 = 0 := rfl
@[simp] theorem cCol_0 : cCol 0 = 0 := rfl
@[simp] theorem cpy_0 : cpy 0 = 0 := rfl
@[simp] theorem cIdx_0_0_0 : cIdx 0 0 0 = 0 := rfl
@[simp] theorem Jx_0 : Jx 0 = 16 := rfl
@[simp] theorem lmat_0 (a : AFinite) : lmat a 0 = piWeak a := rfl
@[simp] theorem rmat_0 (b : AFinite) : rmat b 0 = piColour b := rfl
@[simp] theorem cRow_1 : cRow 1 = 0 := rfl
@[simp] theorem cCol_1 : cCol 1 = 1 := rfl
@[simp] theorem cpy_1 : cpy 1 = 0 := rfl
@[simp] theorem cIdx_0_0_1 : cIdx 0 0 1 = 1 := rfl
@[simp] theorem Jx_1 : Jx 1 = 20 := rfl
@[simp] theorem lmat_1 (a : AFinite) : lmat a 1 = piWeak a := rfl
@[simp] theorem rmat_1 (b : AFinite) : rmat b 1 = piColour b := rfl
@[simp] theorem cRow_2 : cRow 2 = 0 := rfl
@[simp] theorem cCol_2 : cCol 2 = 2 := rfl
@[simp] theorem cpy_2 : cpy 2 = 0 := rfl
@[simp] theorem cIdx_0_0_2 : cIdx 0 0 2 = 2 := rfl
@[simp] theorem Jx_2 : Jx 2 = 24 := rfl
@[simp] theorem lmat_2 (a : AFinite) : lmat a 2 = piWeak a := rfl
@[simp] theorem rmat_2 (b : AFinite) : rmat b 2 = piColour b := rfl
@[simp] theorem cRow_3 : cRow 3 = 0 := rfl
@[simp] theorem cCol_3 : cCol 3 = 3 := rfl
@[simp] theorem cpy_3 : cpy 3 = 0 := rfl
@[simp] theorem cIdx_0_0_3 : cIdx 0 0 3 = 3 := rfl
@[simp] theorem Jx_3 : Jx 3 = 28 := rfl
@[simp] theorem lmat_3 (a : AFinite) : lmat a 3 = piWeak a := rfl
@[simp] theorem rmat_3 (b : AFinite) : rmat b 3 = piColour b := rfl
@[simp] theorem cRow_4 : cRow 4 = 1 := rfl
@[simp] theorem cCol_4 : cCol 4 = 0 := rfl
@[simp] theorem cpy_4 : cpy 4 = 0 := rfl
@[simp] theorem cIdx_0_1_0 : cIdx 0 1 0 = 4 := rfl
@[simp] theorem Jx_4 : Jx 4 = 17 := rfl
@[simp] theorem lmat_4 (a : AFinite) : lmat a 4 = piWeak a := rfl
@[simp] theorem rmat_4 (b : AFinite) : rmat b 4 = piColour b := rfl
@[simp] theorem cRow_5 : cRow 5 = 1 := rfl
@[simp] theorem cCol_5 : cCol 5 = 1 := rfl
@[simp] theorem cpy_5 : cpy 5 = 0 := rfl
@[simp] theorem cIdx_0_1_1 : cIdx 0 1 1 = 5 := rfl
@[simp] theorem Jx_5 : Jx 5 = 21 := rfl
@[simp] theorem lmat_5 (a : AFinite) : lmat a 5 = piWeak a := rfl
@[simp] theorem rmat_5 (b : AFinite) : rmat b 5 = piColour b := rfl
@[simp] theorem cRow_6 : cRow 6 = 1 := rfl
@[simp] theorem cCol_6 : cCol 6 = 2 := rfl
@[simp] theorem cpy_6 : cpy 6 = 0 := rfl
@[simp] theorem cIdx_0_1_2 : cIdx 0 1 2 = 6 := rfl
@[simp] theorem Jx_6 : Jx 6 = 25 := rfl
@[simp] theorem lmat_6 (a : AFinite) : lmat a 6 = piWeak a := rfl
@[simp] theorem rmat_6 (b : AFinite) : rmat b 6 = piColour b := rfl
@[simp] theorem cRow_7 : cRow 7 = 1 := rfl
@[simp] theorem cCol_7 : cCol 7 = 3 := rfl
@[simp] theorem cpy_7 : cpy 7 = 0 := rfl
@[simp] theorem cIdx_0_1_3 : cIdx 0 1 3 = 7 := rfl
@[simp] theorem Jx_7 : Jx 7 = 29 := rfl
@[simp] theorem lmat_7 (a : AFinite) : lmat a 7 = piWeak a := rfl
@[simp] theorem rmat_7 (b : AFinite) : rmat b 7 = piColour b := rfl
@[simp] theorem cRow_8 : cRow 8 = 2 := rfl
@[simp] theorem cCol_8 : cCol 8 = 0 := rfl
@[simp] theorem cpy_8 : cpy 8 = 0 := rfl
@[simp] theorem cIdx_0_2_0 : cIdx 0 2 0 = 8 := rfl
@[simp] theorem Jx_8 : Jx 8 = 18 := rfl
@[simp] theorem lmat_8 (a : AFinite) : lmat a 8 = piWeak a := rfl
@[simp] theorem rmat_8 (b : AFinite) : rmat b 8 = piColour b := rfl
@[simp] theorem cRow_9 : cRow 9 = 2 := rfl
@[simp] theorem cCol_9 : cCol 9 = 1 := rfl
@[simp] theorem cpy_9 : cpy 9 = 0 := rfl
@[simp] theorem cIdx_0_2_1 : cIdx 0 2 1 = 9 := rfl
@[simp] theorem Jx_9 : Jx 9 = 22 := rfl
@[simp] theorem lmat_9 (a : AFinite) : lmat a 9 = piWeak a := rfl
@[simp] theorem rmat_9 (b : AFinite) : rmat b 9 = piColour b := rfl
@[simp] theorem cRow_10 : cRow 10 = 2 := rfl
@[simp] theorem cCol_10 : cCol 10 = 2 := rfl
@[simp] theorem cpy_10 : cpy 10 = 0 := rfl
@[simp] theorem cIdx_0_2_2 : cIdx 0 2 2 = 10 := rfl
@[simp] theorem Jx_10 : Jx 10 = 26 := rfl
@[simp] theorem lmat_10 (a : AFinite) : lmat a 10 = piWeak a := rfl
@[simp] theorem rmat_10 (b : AFinite) : rmat b 10 = piColour b := rfl
@[simp] theorem cRow_11 : cRow 11 = 2 := rfl
@[simp] theorem cCol_11 : cCol 11 = 3 := rfl
@[simp] theorem cpy_11 : cpy 11 = 0 := rfl
@[simp] theorem cIdx_0_2_3 : cIdx 0 2 3 = 11 := rfl
@[simp] theorem Jx_11 : Jx 11 = 30 := rfl
@[simp] theorem lmat_11 (a : AFinite) : lmat a 11 = piWeak a := rfl
@[simp] theorem rmat_11 (b : AFinite) : rmat b 11 = piColour b := rfl
@[simp] theorem cRow_12 : cRow 12 = 3 := rfl
@[simp] theorem cCol_12 : cCol 12 = 0 := rfl
@[simp] theorem cpy_12 : cpy 12 = 0 := rfl
@[simp] theorem cIdx_0_3_0 : cIdx 0 3 0 = 12 := rfl
@[simp] theorem Jx_12 : Jx 12 = 19 := rfl
@[simp] theorem lmat_12 (a : AFinite) : lmat a 12 = piWeak a := rfl
@[simp] theorem rmat_12 (b : AFinite) : rmat b 12 = piColour b := rfl
@[simp] theorem cRow_13 : cRow 13 = 3 := rfl
@[simp] theorem cCol_13 : cCol 13 = 1 := rfl
@[simp] theorem cpy_13 : cpy 13 = 0 := rfl
@[simp] theorem cIdx_0_3_1 : cIdx 0 3 1 = 13 := rfl
@[simp] theorem Jx_13 : Jx 13 = 23 := rfl
@[simp] theorem lmat_13 (a : AFinite) : lmat a 13 = piWeak a := rfl
@[simp] theorem rmat_13 (b : AFinite) : rmat b 13 = piColour b := rfl
@[simp] theorem cRow_14 : cRow 14 = 3 := rfl
@[simp] theorem cCol_14 : cCol 14 = 2 := rfl
@[simp] theorem cpy_14 : cpy 14 = 0 := rfl
@[simp] theorem cIdx_0_3_2 : cIdx 0 3 2 = 14 := rfl
@[simp] theorem Jx_14 : Jx 14 = 27 := rfl
@[simp] theorem lmat_14 (a : AFinite) : lmat a 14 = piWeak a := rfl
@[simp] theorem rmat_14 (b : AFinite) : rmat b 14 = piColour b := rfl
@[simp] theorem cRow_15 : cRow 15 = 3 := rfl
@[simp] theorem cCol_15 : cCol 15 = 3 := rfl
@[simp] theorem cpy_15 : cpy 15 = 0 := rfl
@[simp] theorem cIdx_0_3_3 : cIdx 0 3 3 = 15 := rfl
@[simp] theorem Jx_15 : Jx 15 = 31 := rfl
@[simp] theorem lmat_15 (a : AFinite) : lmat a 15 = piWeak a := rfl
@[simp] theorem rmat_15 (b : AFinite) : rmat b 15 = piColour b := rfl
@[simp] theorem cRow_16 : cRow 16 = 0 := rfl
@[simp] theorem cCol_16 : cCol 16 = 0 := rfl
@[simp] theorem cpy_16 : cpy 16 = 1 := rfl
@[simp] theorem cIdx_1_0_0 : cIdx 1 0 0 = 16 := rfl
@[simp] theorem Jx_16 : Jx 16 = 0 := rfl
@[simp] theorem lmat_16 (a : AFinite) : lmat a 16 = piColour a := rfl
@[simp] theorem rmat_16 (b : AFinite) : rmat b 16 = piWeak b := rfl
@[simp] theorem cRow_17 : cRow 17 = 0 := rfl
@[simp] theorem cCol_17 : cCol 17 = 1 := rfl
@[simp] theorem cpy_17 : cpy 17 = 1 := rfl
@[simp] theorem cIdx_1_0_1 : cIdx 1 0 1 = 17 := rfl
@[simp] theorem Jx_17 : Jx 17 = 4 := rfl
@[simp] theorem lmat_17 (a : AFinite) : lmat a 17 = piColour a := rfl
@[simp] theorem rmat_17 (b : AFinite) : rmat b 17 = piWeak b := rfl
@[simp] theorem cRow_18 : cRow 18 = 0 := rfl
@[simp] theorem cCol_18 : cCol 18 = 2 := rfl
@[simp] theorem cpy_18 : cpy 18 = 1 := rfl
@[simp] theorem cIdx_1_0_2 : cIdx 1 0 2 = 18 := rfl
@[simp] theorem Jx_18 : Jx 18 = 8 := rfl
@[simp] theorem lmat_18 (a : AFinite) : lmat a 18 = piColour a := rfl
@[simp] theorem rmat_18 (b : AFinite) : rmat b 18 = piWeak b := rfl
@[simp] theorem cRow_19 : cRow 19 = 0 := rfl
@[simp] theorem cCol_19 : cCol 19 = 3 := rfl
@[simp] theorem cpy_19 : cpy 19 = 1 := rfl
@[simp] theorem cIdx_1_0_3 : cIdx 1 0 3 = 19 := rfl
@[simp] theorem Jx_19 : Jx 19 = 12 := rfl
@[simp] theorem lmat_19 (a : AFinite) : lmat a 19 = piColour a := rfl
@[simp] theorem rmat_19 (b : AFinite) : rmat b 19 = piWeak b := rfl
@[simp] theorem cRow_20 : cRow 20 = 1 := rfl
@[simp] theorem cCol_20 : cCol 20 = 0 := rfl
@[simp] theorem cpy_20 : cpy 20 = 1 := rfl
@[simp] theorem cIdx_1_1_0 : cIdx 1 1 0 = 20 := rfl
@[simp] theorem Jx_20 : Jx 20 = 1 := rfl
@[simp] theorem lmat_20 (a : AFinite) : lmat a 20 = piColour a := rfl
@[simp] theorem rmat_20 (b : AFinite) : rmat b 20 = piWeak b := rfl
@[simp] theorem cRow_21 : cRow 21 = 1 := rfl
@[simp] theorem cCol_21 : cCol 21 = 1 := rfl
@[simp] theorem cpy_21 : cpy 21 = 1 := rfl
@[simp] theorem cIdx_1_1_1 : cIdx 1 1 1 = 21 := rfl
@[simp] theorem Jx_21 : Jx 21 = 5 := rfl
@[simp] theorem lmat_21 (a : AFinite) : lmat a 21 = piColour a := rfl
@[simp] theorem rmat_21 (b : AFinite) : rmat b 21 = piWeak b := rfl
@[simp] theorem cRow_22 : cRow 22 = 1 := rfl
@[simp] theorem cCol_22 : cCol 22 = 2 := rfl
@[simp] theorem cpy_22 : cpy 22 = 1 := rfl
@[simp] theorem cIdx_1_1_2 : cIdx 1 1 2 = 22 := rfl
@[simp] theorem Jx_22 : Jx 22 = 9 := rfl
@[simp] theorem lmat_22 (a : AFinite) : lmat a 22 = piColour a := rfl
@[simp] theorem rmat_22 (b : AFinite) : rmat b 22 = piWeak b := rfl
@[simp] theorem cRow_23 : cRow 23 = 1 := rfl
@[simp] theorem cCol_23 : cCol 23 = 3 := rfl
@[simp] theorem cpy_23 : cpy 23 = 1 := rfl
@[simp] theorem cIdx_1_1_3 : cIdx 1 1 3 = 23 := rfl
@[simp] theorem Jx_23 : Jx 23 = 13 := rfl
@[simp] theorem lmat_23 (a : AFinite) : lmat a 23 = piColour a := rfl
@[simp] theorem rmat_23 (b : AFinite) : rmat b 23 = piWeak b := rfl
@[simp] theorem cRow_24 : cRow 24 = 2 := rfl
@[simp] theorem cCol_24 : cCol 24 = 0 := rfl
@[simp] theorem cpy_24 : cpy 24 = 1 := rfl
@[simp] theorem cIdx_1_2_0 : cIdx 1 2 0 = 24 := rfl
@[simp] theorem Jx_24 : Jx 24 = 2 := rfl
@[simp] theorem lmat_24 (a : AFinite) : lmat a 24 = piColour a := rfl
@[simp] theorem rmat_24 (b : AFinite) : rmat b 24 = piWeak b := rfl
@[simp] theorem cRow_25 : cRow 25 = 2 := rfl
@[simp] theorem cCol_25 : cCol 25 = 1 := rfl
@[simp] theorem cpy_25 : cpy 25 = 1 := rfl
@[simp] theorem cIdx_1_2_1 : cIdx 1 2 1 = 25 := rfl
@[simp] theorem Jx_25 : Jx 25 = 6 := rfl
@[simp] theorem lmat_25 (a : AFinite) : lmat a 25 = piColour a := rfl
@[simp] theorem rmat_25 (b : AFinite) : rmat b 25 = piWeak b := rfl
@[simp] theorem cRow_26 : cRow 26 = 2 := rfl
@[simp] theorem cCol_26 : cCol 26 = 2 := rfl
@[simp] theorem cpy_26 : cpy 26 = 1 := rfl
@[simp] theorem cIdx_1_2_2 : cIdx 1 2 2 = 26 := rfl
@[simp] theorem Jx_26 : Jx 26 = 10 := rfl
@[simp] theorem lmat_26 (a : AFinite) : lmat a 26 = piColour a := rfl
@[simp] theorem rmat_26 (b : AFinite) : rmat b 26 = piWeak b := rfl
@[simp] theorem cRow_27 : cRow 27 = 2 := rfl
@[simp] theorem cCol_27 : cCol 27 = 3 := rfl
@[simp] theorem cpy_27 : cpy 27 = 1 := rfl
@[simp] theorem cIdx_1_2_3 : cIdx 1 2 3 = 27 := rfl
@[simp] theorem Jx_27 : Jx 27 = 14 := rfl
@[simp] theorem lmat_27 (a : AFinite) : lmat a 27 = piColour a := rfl
@[simp] theorem rmat_27 (b : AFinite) : rmat b 27 = piWeak b := rfl
@[simp] theorem cRow_28 : cRow 28 = 3 := rfl
@[simp] theorem cCol_28 : cCol 28 = 0 := rfl
@[simp] theorem cpy_28 : cpy 28 = 1 := rfl
@[simp] theorem cIdx_1_3_0 : cIdx 1 3 0 = 28 := rfl
@[simp] theorem Jx_28 : Jx 28 = 3 := rfl
@[simp] theorem lmat_28 (a : AFinite) : lmat a 28 = piColour a := rfl
@[simp] theorem rmat_28 (b : AFinite) : rmat b 28 = piWeak b := rfl
@[simp] theorem cRow_29 : cRow 29 = 3 := rfl
@[simp] theorem cCol_29 : cCol 29 = 1 := rfl
@[simp] theorem cpy_29 : cpy 29 = 1 := rfl
@[simp] theorem cIdx_1_3_1 : cIdx 1 3 1 = 29 := rfl
@[simp] theorem Jx_29 : Jx 29 = 7 := rfl
@[simp] theorem lmat_29 (a : AFinite) : lmat a 29 = piColour a := rfl
@[simp] theorem rmat_29 (b : AFinite) : rmat b 29 = piWeak b := rfl
@[simp] theorem cRow_30 : cRow 30 = 3 := rfl
@[simp] theorem cCol_30 : cCol 30 = 2 := rfl
@[simp] theorem cpy_30 : cpy 30 = 1 := rfl
@[simp] theorem cIdx_1_3_2 : cIdx 1 3 2 = 30 := rfl
@[simp] theorem Jx_30 : Jx 30 = 11 := rfl
@[simp] theorem lmat_30 (a : AFinite) : lmat a 30 = piColour a := rfl
@[simp] theorem rmat_30 (b : AFinite) : rmat b 30 = piWeak b := rfl
@[simp] theorem cRow_31 : cRow 31 = 3 := rfl
@[simp] theorem cCol_31 : cCol 31 = 3 := rfl
@[simp] theorem cpy_31 : cpy 31 = 1 := rfl
@[simp] theorem cIdx_1_3_3 : cIdx 1 3 3 = 31 := rfl
@[simp] theorem Jx_31 : Jx 31 = 15 := rfl
@[simp] theorem lmat_31 (a : AFinite) : lmat a 31 = piColour a := rfl
@[simp] theorem rmat_31 (b : AFinite) : rmat b 31 = piWeak b := rfl

@[simp] theorem piWeak_af0 : piWeak ((1 : ℂ), (0 : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af0 : piColour ((1 : ℂ), (0 : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af1 : piWeak (Complex.I, (0 : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, (-Complex.I)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af1 : piColour (Complex.I, (0 : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![Complex.I, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af2 : piWeak ((0 : ℂ), (⟨1, 0, 0, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af2 : piColour ((0 : ℂ), (⟨1, 0, 0, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af3 : piWeak ((0 : ℂ), (⟨0, 1, 0, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![Complex.I, 0, 0, 0; 0, (-Complex.I), 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af3 : piColour ((0 : ℂ), (⟨0, 1, 0, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af4 : piWeak ((0 : ℂ), (⟨0, 0, 1, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 1, 0, 0; (-1), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af4 : piColour ((0 : ℂ), (⟨0, 0, 1, 0⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af5 : piWeak ((0 : ℂ), (⟨0, 0, 0, 1⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af5 : piColour ((0 : ℂ), (⟨0, 0, 0, 1⟩ : Quaternion ℝ), (0 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af6 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af6 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af7 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af7 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af8 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af8 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 0 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af9 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af9 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af10 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af10 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af11 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af11 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 1 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af12 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af12 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 0 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af13 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af13 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 1 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piWeak_af14 : piWeak ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]
@[simp] theorem piColour_af14 : piColour ((0 : ℂ), (0 : Quaternion ℝ), (Matrix.single 2 2 1 : Matrix (Fin 3) (Fin 3) ℂ)) = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, colourMat, quatM2_unit_i, quatM2_unit_j, quatM2_unit_k, quatM2_unit_one, qI, qJ, qK,
      Matrix.single_apply]

end Compatibility.NCG
