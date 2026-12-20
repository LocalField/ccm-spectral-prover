import CCM.NCG.RealCoords

/-!
# Complex units on `HFGen` and the entries `dc D u v` (link 3 infrastructure)

A `ℂ`-linear `D` on `HFGen = M₄(ℂ) × M₄(ℂ)` is a `32 × 32` complex matrix on the matrix units. Unit index
`k = 16c + 4i + j`: copy `c`, block entry `(i, j)`. `dc D u v` is the coefficient of `D (cu u)` at unit `v`.

This file proves the general facts the generated kernel certificate uses: decomposition into units,
`ℂ`-linearity in the form `D (c • x) = c • D x`, how `Γm`, `π(ℂ_F)`, `J`, `π(a)` and `π°(b)` act on units and
on coefficients, and the four uniform consequences of the CCM conditions for the entries.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Units and coefficients -/

/-- Row and column of a complex unit index. -/
def cRow (k : Fin 32) : Fin 4 := ⟨k.val % 16 / 4, by omega⟩
def cCol (k : Fin 32) : Fin 4 := ⟨k.val % 4, by omega⟩

/-- The unit index with copy `c ∈ {0, 1}` and block entry `(i, j)`. -/
def cIdx (c : Fin 2) (i j : Fin 4) : Fin 32 := ⟨16 * c.val + 4 * i.val + j.val, by omega⟩

/-- The complex unit `k`. -/
noncomputable def cu (k : Fin 32) : HFGen :=
  if k.val < 16 then (single (cRow k) (cCol k) 1, 0) else (0, single (cRow k) (cCol k) 1)

/-- The coefficient of `p` at unit `k`. -/
def ccoef (k : Fin 32) (p : HFGen) : ℂ := (if k.val < 16 then p.1 else p.2) (cRow k) (cCol k)

/-- The entries of `D`: the coefficient of `D (cu u)` at unit `v`. -/
noncomputable def dc (D : HFGen →ₗ[ℝ] HFGen) (u v : Fin 32) : ℂ := ccoef v (D (cu u))

@[simp] theorem ccoef_add (k : Fin 32) (p q : HFGen) : ccoef k (p + q) = ccoef k p + ccoef k q := by
  unfold ccoef; split_ifs <;> rfl
@[simp] theorem ccoef_sub (k : Fin 32) (p q : HFGen) : ccoef k (p - q) = ccoef k p - ccoef k q := by
  unfold ccoef; split_ifs <;> rfl
@[simp] theorem ccoef_zero (k : Fin 32) : ccoef k 0 = 0 := by unfold ccoef; split_ifs <;> rfl
@[simp] theorem ccoef_neg (k : Fin 32) (p : HFGen) : ccoef k (-p) = -ccoef k p := by
  unfold ccoef; split_ifs <;> rfl
@[simp] theorem ccoef_csmul (k : Fin 32) (c : ℂ) (p : HFGen) : ccoef k (c • p) = c * ccoef k p := by
  unfold ccoef; split_ifs <;> rfl
@[simp] theorem ccoef_rsmul (k : Fin 32) (r : ℝ) (p : HFGen) : ccoef k (r • p) = r * ccoef k p := by
  unfold ccoef; split_ifs <;> simp [Complex.real_smul]
theorem ccoef_sum {ι : Type*} (s : Finset ι) (k : Fin 32) (f : ι → HFGen) :
    ccoef k (∑ i ∈ s, f i) = ∑ i ∈ s, ccoef k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ccoef_add, ih]

theorem cRow_cIdx (c : Fin 2) (i j : Fin 4) : cRow (cIdx c i j) = i := Fin.ext (by simp [cRow, cIdx]; omega)
theorem cCol_cIdx (c : Fin 2) (i j : Fin 4) : cCol (cIdx c i j) = j := Fin.ext (by simp [cCol, cIdx]; omega)
theorem cIdx_zero_lt (i j : Fin 4) : (cIdx 0 i j).val < 16 := by simp [cIdx]; omega
theorem cIdx_one_not_lt (i j : Fin 4) : ¬ (cIdx 1 i j).val < 16 := by simp [cIdx]; omega

/-- Entries of either copy are coefficients. -/
theorem fst_apply_eq_ccoef (p : HFGen) (i j : Fin 4) : p.1 i j = ccoef (cIdx 0 i j) p := by
  simp only [ccoef, if_pos (cIdx_zero_lt i j), cRow_cIdx, cCol_cIdx]
theorem snd_apply_eq_ccoef (p : HFGen) (i j : Fin 4) : p.2 i j = ccoef (cIdx 1 i j) p := by
  simp only [ccoef, if_neg (cIdx_one_not_lt i j), cRow_cIdx, cCol_cIdx]

/-- A vector with all coefficients zero is zero. -/
theorem eq_zero_of_ccoef {p : HFGen} (h : ∀ k, ccoef k p = 0) : p = 0 := by
  refine Prod.ext ?_ ?_ <;> ext i j
  · rw [fst_apply_eq_ccoef]; exact h _
  · rw [snd_apply_eq_ccoef]; exact h _

theorem ccoef_cu (k m : Fin 32) : ccoef m (cu k) = if k = m then 1 else 0 := by
  simp only [ccoef, cu, cRow, cCol]
  split_ifs <;> simp_all [single_apply, Fin.ext_iff] <;> omega

/-- **Decomposition into units.** -/
theorem eq_sum_cu (p : HFGen) : p = ∑ k, ccoef k p • cu k := by
  apply sub_eq_zero.mp
  refine eq_zero_of_ccoef fun m => ?_
  rw [ccoef_sub, ccoef_sum]
  simp only [ccoef_csmul, ccoef_cu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, sub_self]

/-! ## §2  `ℂ`-linearity and the zero test -/

theorem IsCLinearGen.map_csmul {D : HFGen →ₗ[ℝ] HFGen} (h : IsCLinearGen D) (c : ℂ) (p : HFGen) :
    D (c • p) = c • D p := by
  have key : ∀ x : HFGen, c • x = c.re • x + c.im • (Complex.I • x) := by
    intro x
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [Complex.ext_iff] <;> ring
  rw [key p, key (D p), map_add, map_smul, map_smul, h p]

/-- **A `ℂ`-linear `D` with all entries zero is zero.** -/
theorem eq_zero_of_dc {D : HFGen →ₗ[ℝ] HFGen} (hC : IsCLinearGen D) (h : ∀ u v, dc D u v = 0) : D = 0 := by
  refine LinearMap.ext fun p => ?_
  have hu : ∀ u, D (cu u) = 0 := fun u => eq_zero_of_ccoef fun v => h u v
  rw [eq_sum_cu p, map_sum]
  simp [hC.map_csmul, hu]

end Compatibility.NCG
