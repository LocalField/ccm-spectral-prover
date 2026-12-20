import CCM.NCG.Classification.Units

/-!
# Uniform consequences of the CCM conditions for the entries `dc D u v` (link 3)

Four of the six conditions say something about every entry at once:
* `dc_eq_zero_of_grade` (odd for `Γm`): entries between units of equal grading vanish;
* `dc_eq_zero_of_cfType` (`[D, π(ℂ_F)] = 0`): entries between units of different `ℂ_F` character vanish;
* `dc_J` (`JD = DJ`): `dc D (Jx u) (Jx v) = star (dc D u v)`;
* `dc_sa` (self-adjoint, with `ℂ`-linearity): `dc D v u = star (dc D u v)`.
Order-one is used instance by instance, through `bimodL_cu`, `bimodR_cu`, `ccoef_bimodL`, `ccoef_bimodR`.
-/

namespace Compatibility.NCG

open Matrix

/-- The copy of a unit, as `Fin 2`. -/
def cpy (k : Fin 32) : Fin 2 := if k.val < 16 then 0 else 1

@[simp] theorem cpy_cIdx (c : Fin 2) (i j : Fin 4) : cpy (cIdx c i j) = c := by
  fin_cases c <;> simp [cpy, cIdx] <;> omega

theorem cu_cIdx (c : Fin 2) (i j : Fin 4) :
    cu (cIdx c i j) = if c = 0 then (single i j 1, 0) else (0, single i j 1) := by
  fin_cases c
  · simp [cu, if_pos (cIdx_zero_lt i j), cRow_cIdx, cCol_cIdx]
  · simp [cu, if_neg (cIdx_one_not_lt i j), cRow_cIdx, cCol_cIdx]

theorem ccoef_cIdx (c : Fin 2) (i j : Fin 4) (p : HFGen) :
    ccoef (cIdx c i j) p = if c = 0 then p.1 i j else p.2 i j := by
  fin_cases c
  · simp [← fst_apply_eq_ccoef]
  · simp [← snd_apply_eq_ccoef]

theorem cIdx_cRow_cCol (k : Fin 32) : cIdx (cpy k) (cRow k) (cCol k) = k := by
  ext; simp only [cIdx, cpy, cRow, cCol]; split_ifs <;> simp <;> omega

/-- `D` on units, entrywise. -/
theorem D_cu_eq (D : HFGen →ₗ[ℝ] HFGen) (u : Fin 32) : D (cu u) = ∑ v, dc D u v • cu v := eq_sum_cu _

@[simp] theorem ccoef_D_cu (D : HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) : ccoef v (D (cu u)) = dc D u v := rfl

/-! ## §1  Grading -/

/-- The `Γm` eigenvalue of a unit. -/
def grade (k : Fin 32) : ℤ :=
  if k.val < 16 then (if (cRow k).val < 2 then 1 else -1) else (if (cCol k).val < 2 then -1 else 1)

theorem chi_mul_apply (M : HFBlock) (i j : Fin 4) :
    (chiralityMatrix * M) i j = (if i.val < 2 then 1 else -1) * M i j := by
  fin_cases i <;> simp [chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem mul_negChi_apply (M : HFBlock) (i j : Fin 4) :
    (M * -chiralityMatrix) i j = -(if j.val < 2 then 1 else -1) * M i j := by
  fin_cases j <;> simp [chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem ccoef_gammaMixGen (k : Fin 32) (X : HFGen) :
    ccoef k (gammaMixGen X) = (grade k : ℂ) * ccoef k X := by
  unfold ccoef grade
  by_cases hk : k.val < 16
  · simp only [if_pos hk, gammaMixGen_apply, chi_mul_apply]; split_ifs <;> simp
  · simp only [if_neg hk, gammaMixGen_apply, mul_negChi_apply]; split_ifs <;> simp

theorem gammaMixGen_cu (k : Fin 32) : gammaMixGen (cu k) = (grade k : ℝ) • cu k := by
  apply sub_eq_zero.mp; refine eq_zero_of_ccoef fun m => ?_
  rw [ccoef_sub, ccoef_gammaMixGen, ccoef_rsmul, ccoef_cu]
  split_ifs with h
  · subst h; simp
  · simp

/-- **Odd for `Γm`:** entries between units of equal grading vanish. -/
theorem dc_eq_zero_of_grade {D : HFGen →ₗ[ℝ] HFGen} (hO : IsOddFor gammaMixGen D) (u v : Fin 32)
    (hg : grade u = grade v) : dc D u v = 0 := by
  have e := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => ccoef v (T (cu u))) hO
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply, ccoef_add, ccoef_zero,
    ccoef_gammaMixGen, gammaMixGen_cu, map_smul, ccoef_rsmul, ccoef_D_cu, hg] at e
  have hg1 : (grade v : ℂ) ≠ 0 := by
    have : grade v = 1 ∨ grade v = -1 := by unfold grade; split_ifs <;> simp
    rcases this with h | h <;> simp [h]
  have : (2 * (grade v : ℂ)) * dc D u v = 0 := by rw [← e]; push_cast; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hg1)
  · exact h

/-! ## §2  `ℂ_F` -/

/-- The `ℂ_F` character of a unit: `0 ↦ λ`, `1 ↦ λ̄`, `2 ↦ 0`. -/
def cfType (k : Fin 32) : Fin 3 :=
  if k.val < 16 then (if (cRow k).val % 2 = 0 then 0 else 1) else (if (cRow k).val = 0 then 0 else 2)

/-- The character's value. -/
noncomputable def cfChar (t : Fin 3) (l : ℂ) : ℂ := if t = 0 then l else if t = 1 then star l else 0

theorem weakCF_mul_apply (l : ℂ) (M : HFBlock) (i j : Fin 4) :
    (weakCF l * M) i j = cfChar (if i.val % 2 = 0 then 0 else 1) l * M i j := by
  fin_cases i <;> simp [weakCF, weakMat, cfChar, Matrix.mul_apply, Fin.sum_univ_four]

theorem colourCF_mul_apply (l : ℂ) (M : HFBlock) (i j : Fin 4) :
    (colourMat l 0 * M) i j = cfChar (if i.val = 0 then 0 else 2) l * M i j := by
  fin_cases i <;> simp [colourMat, cfChar, Matrix.mul_apply, Fin.sum_univ_four]

theorem ccoef_piCF (l : ℂ) (k : Fin 32) (X : HFGen) :
    ccoef k (piCF l X) = cfChar (cfType k) l * ccoef k X := by
  unfold ccoef cfType
  by_cases hk : k.val < 16
  · simp only [if_pos hk, piCF, prodEnd_apply, L, LinearMap.mulLeft_apply, weakCF_mul_apply]
  · simp only [if_neg hk, piCF, prodEnd_apply, L, LinearMap.mulLeft_apply, colourCF_mul_apply]

theorem piCF_cu (l : ℂ) (k : Fin 32) : piCF l (cu k) = cfChar (cfType k) l • cu k := by
  apply sub_eq_zero.mp; refine eq_zero_of_ccoef fun m => ?_
  rw [ccoef_sub, ccoef_piCF, ccoef_csmul, ccoef_cu]
  split_ifs with h
  · subst h; simp
  · simp

/-- Different characters differ at `λ = 1` or at `λ = i`. -/
theorem cfChar_sep (a b : Fin 3) (h : a ≠ b) :
    cfChar a 1 - cfChar b 1 ≠ 0 ∨ cfChar a Complex.I - cfChar b Complex.I ≠ 0 := by
  fin_cases a <;> fin_cases b <;> simp [cfChar, Complex.ext_iff] at h ⊢ <;> norm_num

/-- **`[D, π(ℂ_F)] = 0`:** entries between units of different `ℂ_F` character vanish. -/
theorem dc_eq_zero_of_cfType {D : HFGen →ₗ[ℝ] HFGen} (hC : IsCLinearGen D)
    (hF : ∀ l : ℂ, D * piCF l = piCF l * D) (u v : Fin 32) (ht : cfType u ≠ cfType v) : dc D u v = 0 := by
  have key : ∀ l : ℂ, (cfChar (cfType u) l - cfChar (cfType v) l) * dc D u v = 0 := fun l => by
    have e := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => ccoef v (T (cu u))) (hF l)
    simp only [Module.End.mul_apply, piCF_cu, hC.map_csmul, ccoef_csmul, ccoef_D_cu, ccoef_piCF] at e
    rw [sub_mul, e, sub_self]
  rcases cfChar_sep _ _ ht with h | h
  · exact (mul_eq_zero.mp (key 1)).resolve_left h
  · exact (mul_eq_zero.mp (key Complex.I)).resolve_left h

/-! ## §3  `J` -/

/-- The `J`-partner of a unit: `(c, i, j) ↦ (1 − c, j, i)`. -/
def Jx (k : Fin 32) : Fin 32 := cIdx (if k.val < 16 then 1 else 0) (cCol k) (cRow k)

theorem ccoef_swapJ (k : Fin 32) (X : HFGen) : ccoef k (swapJ X) = star (ccoef (Jx k) X) := by
  by_cases hk : k.val < 16
  · have hJ : Jx k = cIdx 1 (cCol k) (cRow k) := by simp [Jx, hk]
    rw [hJ, ← snd_apply_eq_ccoef]; simp [ccoef, hk, Matrix.conjTranspose_apply]
  · have hJ : Jx k = cIdx 0 (cCol k) (cRow k) := by simp [Jx, hk]
    rw [hJ, ← fst_apply_eq_ccoef]; simp [ccoef, hk, Matrix.conjTranspose_apply]

theorem Jx_Jx (k : Fin 32) : Jx (Jx k) = k := by
  revert k; decide

theorem swapJ_cu (k : Fin 32) : swapJ (cu k) = cu (Jx k) := by
  apply sub_eq_zero.mp; refine eq_zero_of_ccoef fun m => ?_
  rw [ccoef_sub, ccoef_swapJ, ccoef_cu, ccoef_cu]
  by_cases h : k = Jx m
  · subst h; simp [Jx_Jx]
  · have h' : Jx k ≠ m := fun e => h (by rw [← e, Jx_Jx])
    simp [h, h']

/-- **`JD = DJ`:** `dc D (Jx u) (Jx v) = star (dc D u v)`. -/
theorem dc_J {D : HFGen →ₗ[ℝ] HFGen} (hJ : swapJ * D = D * swapJ) (u v : Fin 32) :
    dc D (Jx u) (Jx v) = star (dc D u v) := by
  have e := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => ccoef (Jx v) (T (cu u))) hJ
  simp only [Module.End.mul_apply, ccoef_swapJ, Jx_Jx, swapJ_cu, ccoef_D_cu] at e
  exact e.symm

/-! ## §4  Self-adjointness -/

theorem frobPair_single_left (i j : Fin 4) (b : HFBlock) : frobPair (single i j 1) b = b i j := by
  simp [frobPair, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, ite_and,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem frobPair_conj_symm (a b : HFBlock) : frobPair a b = star (frobPair b a) := by
  simp only [frobPair]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

@[simp] theorem frobPair_zero_left (b : HFBlock) : frobPair 0 b = 0 := by simp [frobPair]

theorem frobPairGen_cu_left (k : Fin 32) (X : HFGen) : frobPairGen (cu k) X = ccoef k X := by
  by_cases hk : k.val < 16
  · simp only [cu, ccoef, if_pos hk, frobPairGen, frobPair_single_left, frobPair_zero_left, add_zero]
  · simp only [cu, ccoef, if_neg hk, frobPairGen, frobPair_single_left, frobPair_zero_left, zero_add]

/-- With `ℂ`-linearity, the real self-adjointness condition is the complex one. -/
theorem frobPairGen_symm_of {D : HFGen →ₗ[ℝ] HFGen} (hS : IsSelfAdjointGen D) (hC : IsCLinearGen D)
    (p q : HFGen) : frobPairGen (D p) q = frobPairGen p (D q) := by
  have smulR : ∀ (x y : HFGen) (c : ℂ), frobPairGen x (c • y) = c * frobPairGen x y := fun x y c => by
    simp only [frobPairGen, Prod.smul_fst, Prod.smul_snd, frobPair_smul_right]; ring
  have h1 := hS p q
  have h2 := hS p (Complex.I • q)
  rw [smulR, hC.map_csmul, smulR] at h2
  apply Complex.ext h1
  simpa using h2

/-- **Self-adjoint:** `dc D v u = star (dc D u v)`. -/
theorem dc_sa {D : HFGen →ₗ[ℝ] HFGen} (hS : IsSelfAdjointGen D) (hC : IsCLinearGen D) (u v : Fin 32) :
    dc D v u = star (dc D u v) := by
  have e := frobPairGen_symm_of hS hC (cu u) (cu v)
  have s : frobPairGen (D (cu u)) (cu v) = star (frobPairGen (cu v) (D (cu u))) := by
    simp only [frobPairGen, star_add, ← frobPair_conj_symm]
  rw [s, frobPairGen_cu_left, frobPairGen_cu_left] at e
  exact e.symm

/-! ## §5  `π(a)` and `π°(b)` on units and on coefficients -/

/-- The block matrix `π(a)` uses on the copy of `k`. -/
noncomputable def lmat (a : AFinite) (k : Fin 32) : HFBlock := if k.val < 16 then piWeak a else piColour a
/-- The block matrix `π°(b)` uses on the copy of `k`. -/
noncomputable def rmat (b : AFinite) (k : Fin 32) : HFBlock := if k.val < 16 then piColour b else piWeak b

theorem mul_single_one (M : HFBlock) (i j : Fin 4) : M * single i j 1 = ∑ m, M m i • single m j 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem single_one_mul (M : HFBlock) (i j : Fin 4) : single i j 1 * M = ∑ m, M j m • single i m 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem cu_of_lt {k : Fin 32} (hk : k.val < 16) : cu k = (single (cRow k) (cCol k) 1, 0) := by
  simp [cu, hk]
theorem cu_of_not_lt {k : Fin 32} (hk : ¬ k.val < 16) : cu k = (0, single (cRow k) (cCol k) 1) := by
  simp [cu, hk]

theorem bimodL_cu (a : AFinite) (k : Fin 32) :
    bimodLCCM a (cu k) = ∑ m, (lmat a k) m (cRow k) • cu (cIdx (cpy k) m (cCol k)) := by
  by_cases hk : k.val < 16
  · have hc : cpy k = 0 := by simp [cpy, hk]
    rw [cu_of_lt hk]
    simp only [hc, cu_cIdx, if_true, lmat, if_pos hk, bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply]
    refine Prod.ext ?_ ?_
    · simp [mul_single_one, Prod.fst_sum, Matrix.smul_single]
    · simp [Prod.snd_sum]
  · have hc : cpy k = 1 := by simp [cpy, hk]
    rw [cu_of_not_lt hk]
    simp only [hc, cu_cIdx, one_ne_zero, if_false, lmat, if_neg hk, bimodLCCM, prodEnd_apply, L,
      LinearMap.mulLeft_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [mul_single_one, Prod.snd_sum, Matrix.smul_single]

theorem bimodR_cu (b : AFinite) (k : Fin 32) :
    bimodRCCM b (cu k) = ∑ m, (rmat b k) (cCol k) m • cu (cIdx (cpy k) (cRow k) m) := by
  by_cases hk : k.val < 16
  · have hc : cpy k = 0 := by simp [cpy, hk]
    rw [cu_of_lt hk]
    simp only [hc, cu_cIdx, if_true, rmat, if_pos hk, bimodRCCM, prodEnd_apply, R_op,
      LinearMap.mulRight_apply]
    refine Prod.ext ?_ ?_
    · simp [single_one_mul, Prod.fst_sum, Matrix.smul_single]
    · simp [Prod.snd_sum]
  · have hc : cpy k = 1 := by simp [cpy, hk]
    rw [cu_of_not_lt hk]
    simp only [hc, cu_cIdx, one_ne_zero, if_false, rmat, if_neg hk, bimodRCCM, prodEnd_apply, R_op,
      LinearMap.mulRight_apply]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [single_one_mul, Prod.snd_sum, Matrix.smul_single]

theorem ccoef_bimodL (a : AFinite) (k : Fin 32) (X : HFGen) :
    ccoef k (bimodLCCM a X) = ∑ m, (lmat a k) (cRow k) m * ccoef (cIdx (cpy k) m (cCol k)) X := by
  by_cases hk : k.val < 16
  · have hc : cpy k = 0 := by simp [cpy, hk]
    simp only [hc, ← fst_apply_eq_ccoef]
    simp [ccoef, hk, lmat, bimodLCCM, prodEnd_apply, L, Matrix.mul_apply]
  · have hc : cpy k = 1 := by simp [cpy, hk]
    simp only [hc, ← snd_apply_eq_ccoef]
    simp [ccoef, hk, lmat, bimodLCCM, prodEnd_apply, L, Matrix.mul_apply]

theorem ccoef_bimodR (b : AFinite) (k : Fin 32) (X : HFGen) :
    ccoef k (bimodRCCM b X) = ∑ m, (rmat b k) m (cCol k) * ccoef (cIdx (cpy k) (cRow k) m) X := by
  by_cases hk : k.val < 16
  · have hc : cpy k = 0 := by simp [cpy, hk]
    simp only [hc, ← fst_apply_eq_ccoef]
    simp [ccoef, hk, rmat, bimodRCCM, prodEnd_apply, R_op, Matrix.mul_apply, mul_comm]
  · have hc : cpy k = 1 := by simp [cpy, hk]
    simp only [hc, ← snd_apply_eq_ccoef]
    simp [ccoef, hk, rmat, bimodRCCM, prodEnd_apply, R_op, Matrix.mul_apply, mul_comm]

theorem bimodLCCM_csmul (a : AFinite) (c : ℂ) (x : HFGen) : bimodLCCM a (c • x) = c • bimodLCCM a x := by
  simp [bimodLCCM, prodEnd_apply, L, Matrix.mul_smul]
theorem bimodRCCM_csmul (b : AFinite) (c : ℂ) (x : HFGen) : bimodRCCM b (c • x) = c • bimodRCCM b x := by
  simp [bimodRCCM, prodEnd_apply, R_op, Matrix.smul_mul]

theorem quatM2_unit_i : quatM2 (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = qI := by simp [quatM2_apply]
theorem quatM2_unit_j : quatM2 (⟨0, 0, 1, 0⟩ : Quaternion ℝ) = qJ := by simp [quatM2_apply]
theorem quatM2_unit_k : quatM2 (⟨0, 0, 0, 1⟩ : Quaternion ℝ) = qK := by simp [quatM2_apply]
theorem quatM2_unit_one : quatM2 (⟨1, 0, 0, 0⟩ : Quaternion ℝ) = 1 := by simp [quatM2_apply]

end Compatibility.NCG
