import CCM.Fuzzy.RealCovariance

/-!
# Is the unimodular cut gauge-invariant? (real form, link 5)

Chamseddine–Connes impose unimodularity pointwise, `Tr_{H_F} A(x) = 0`. On a commutative base that condition is
gauge-invariant, because the gauge group acts pointwise. In the fuzzy real form the base is `M_N(ℝ)`, and a unitary of
`M_N(ℝ) ⊗ A_F` can mix the base index with colour (`M_N(ℝ) ⊗ M₃(ℂ) = M_{3N}(ℂ)`). The partial trace over `H_F` then
stops commuting with the gauge action. Prereg §12.5 flagged this; this file settles it.

* §1 `psi_mul`, `psi_one`: `ψ` is a unital ring map, so `ψ(V)` is a unitary of the real carrier when `V` is unitary in
  `M_N(A_F)`, and `ψ(V) ψ(Y) ψ(V)* = ψ(VYV*)`.
* §2 The counterexample at `N = 2`. `condY` is colour `diag(i, −i, 0)` in the `(0,0)` slot, so `τ(Y) = 0`. `swapV` swaps
  colour slot 1 of base index 0 with colour slot 0 of base index 1. `tau_conj_condY`: `τ(VYV*)₀₀ = 4i`.
* §3 ★★ `unimodular_not_gauge_invariant`: for every background `∇⁰` (in particular every real `L`,
  `real_unimodular_not_gauge_invariant`), one of `A = 0`, `A = ψ(Y)` is unimodular and its gauge transform
  `A′ = uAu* + u[∇⁰, u*]` has `Im Tr_{H_F} A′ ≠ 0`. This breaks both the full cut `Tr_{H_F} A = 0` (`skewRealU`) and the
  record's weaker cut `Im Tr_{H_F} A = 0` (`record_real.py`, `τ_μ = 0`). In the record's coordinates the gauge action is
  `Y ↦ VYV*`, and `tau_condY`, `tau_conj_condY` are that statement directly.
* §4 ★ `trace_gauge_invariant`: the total trace `Tr_H A` is gauge-invariant, so the global cut (one condition per `μ`) is.
  `trace_psi`: `Tr_H ψ(M) = N · Tr τ(M)`. Vacuity witness `trace_psi_centralColour`: the constant central colour mode has
  `Tr_H = 12 i N² ≠ 0`, so the global cut removes the condensed direction of prereg §12. At `N = 1` the two cuts agree
  (`trF_one_eq_zero_iff`), which recovers the commutative statement (`unimodular_gauge_invariant_one`).
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  `ψ` is a unital ring map -/

theorem piF_zero' : piF (0 : AFinite) = 0 := map_zero piFL

theorem piF_sum {ι : Type*} (s : Finset ι) (f : ι → AFinite) : piF (∑ i ∈ s, f i) = ∑ i ∈ s, piF (f i) :=
  map_sum piFL f s

theorem psi_mul (M M' : Matrix (Fin N) (Fin N) AFinite) : psi N (M * M') = psi N M * psi N M' := by
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [psi_apply, Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [psi_apply]
  by_cases hbd : b = d
  · subst hbd
    rw [if_pos rfl, piF_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [piF_mul, Matrix.mul_apply]
    · intro h _ hh; simp [Ne.symm hh]
    · simp
  · rw [if_neg hbd]
    symm
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hbh : b = h
    · subst hbh; simp [hbd]
    · simp [hbh]

theorem psi_one : psi N (1 : Matrix (Fin N) (Fin N) AFinite) = 1 := by
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  rw [psi_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · subst hbd
    by_cases hac : a = c
    · subst hac; simp [piF_one, Matrix.one_apply]
    · simp [hac, piF_zero']
  · simp [hbd]

/-! ## §2  The counterexample at `N = 2` -/

/-- `Tr π_F(0, 0, m) = 4 Tr m`. -/
theorem traceT_colour (m : Matrix (Fin 3) (Fin 3) ℂ) : traceT ((0, 0, m) : AFinite) = 4 * trace m := by
  show trace (piF ((0, 0, m) : AFinite)) = 4 * trace m
  rw [trace_piF, piWeak_apply, piColour_apply]
  simp [Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_three, weakMat, colourMat]

/-- The colour matrix `diag(i, −i, 0)`: traceless, anti-Hermitian. -/
noncomputable def colDiag : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![Complex.I, -Complex.I, 0]

/-- `Y`: `(0, 0, diag(i, −i, 0))` in the `(0,0)` slot of `M₂(A_F)`, zero elsewhere. -/
noncomputable def condY : Matrix (Fin 2) (Fin 2) AFinite := single 0 0 ((0, 0, colDiag) : AFinite)

/-- The colour blocks of the swap `(base 0, colour 1) ↔ (base 1, colour 0)` on `ℂ² ⊗ ℂ³`. -/
noncomputable def swapB : Fin 2 → Fin 2 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![![diagonal ![1, 0, 1], single 1 0 1], ![single 0 1 1, diagonal ![0, 1, 1]]]

/-- `V`: the identity on the `ℂ` and `ℍ` summands, the swap on the colour summand `M₂(M₃(ℂ)) = M₆(ℂ)`. -/
noncomputable def swapV : Matrix (Fin 2) (Fin 2) AFinite :=
  Matrix.of fun i j => ((if i = j then 1 else 0 : ℂ), (if i = j then 1 else 0 : Quaternion ℝ), swapB i j)

theorem condY_skew : condY ∈ skewSub (Matrix (Fin 2) (Fin 2) AFinite) := by
  rw [mem_skewSub, star_eq_conjTranspose]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    refine Prod.ext (by simp [condY]) (Prod.ext (by simp [condY]) ?_) <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [condY, colDiag, conjTranspose_apply]

theorem tau_condY : tau 2 condY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tau, condY, LinearMap.mapMatrix_apply, traceT_colour, colDiag, Matrix.trace, Fin.sum_univ_three]

theorem swapV_unitary : swapV * swapVᴴ = 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [swapV, swapB, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.single_apply, diagonal_apply]

/-- `(VYV*)₀₀ = (0, 0, diag(i, 0, 0))`. -/
theorem conj_condY_00 : (swapV * condY * swapVᴴ) 0 0 = ((0, 0, single 0 0 Complex.I) : AFinite) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [swapV, swapB, condY, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.single_apply]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [colDiag, Matrix.mul_apply, diagonal_apply]

/-- ★ **The record's picture.** `τ(Y) = 0`, but `τ(VYV*)₀₀ = 4i`: colour `+i` now sits at base index 0 and `−i` at
base index 1. -/
theorem tau_conj_condY : tau 2 (swapV * condY * swapVᴴ) 0 0 = 4 * Complex.I := by
  show traceT ((swapV * condY * swapVᴴ) 0 0) = _
  rw [conj_condY_00, traceT_colour]
  simp [Matrix.trace]

/-! ## §3  ★★ The local cut is not gauge-invariant -/

/-- `u = ψ(V)`, a unitary of the real carrier. -/
noncomputable def swapU : Matrix ((Fin 2 × Fin 2) × Fin 32) ((Fin 2 × Fin 2) × Fin 32) ℂ := psi 2 swapV

theorem swapU_mem : swapU ∈ realAlg 2 := ⟨swapV, rfl⟩

theorem swapU_unitary : swapU * swapUᴴ = 1 := by
  rw [swapU, ← psi_conjTranspose, ← psi_mul, swapV_unitary, psi_one]

theorem psi_condY_mem : psi 2 condY ∈ skewRealU 2 :=
  ⟨⟨⟨condY, rfl⟩, psi_mem_skew condY_skew⟩, (trF_psi_eq_zero_iff condY).2 tau_condY⟩

theorem trF_conj_condY : trF 2 (swapU * psi 2 condY * swapUᴴ) (0, 0) (0, 0) = 4 * Complex.I := by
  rw [swapU, ← psi_conjTranspose, ← psi_mul, ← psi_mul, trF_psi, kroneckerMap_apply, tau_conj_condY]
  simp

/-- ★★ **The unimodular cut is not gauge-invariant (`N = 2`).** For every background `∇⁰`, one of `A = 0` and
`A = ψ(Y)` lies in `skewRealU 2` (`Tr_{H_F} A = 0`), while its gauge transform `A′ = uAu* + u[∇⁰, u*]` by the real
unitary `u = ψ(V)` has `Im Tr_{H_F} A′ ≠ 0`. So neither the full cut nor the record's `Im` cut is preserved.
Proof: `A ↦ A′` is affine with linear part `uAu*`, and `trF(u ψ(Y) u*)₀₀ = 4i`. -/
theorem unimodular_not_gauge_invariant (n : Matrix ((Fin 2 × Fin 2) × Fin 32) ((Fin 2 × Fin 2) × Fin 32) ℂ) :
    ∃ A ∈ skewRealU 2,
      (trF 2 (swapU * A * swapUᴴ + swapU * (n * swapUᴴ - swapUᴴ * n)) (0, 0) (0, 0)).im ≠ 0 := by
  by_cases hc : (trF 2 (swapU * (n * swapUᴴ - swapUᴴ * n)) (0, 0) (0, 0)).im = 0
  · refine ⟨psi 2 condY, psi_condY_mem, ?_⟩
    rw [map_add, Matrix.add_apply, Complex.add_im, hc, add_zero, trF_conj_condY]
    simp
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    simpa using hc

/-- ★★ The same, at the real form's own `∇⁰_μ = vacNab (realL Lr) μ`, for every real `L` (`real_gauge_covariance`
applies: `swapU_mem`, `swapU_unitary`). -/
theorem real_unimodular_not_gauge_invariant (Lr : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ) (μ : Fin 4) :
    ∃ A ∈ skewRealU 2,
      (trF 2 (swapU * A * swapUᴴ + swapU * (vacNab (realL Lr) μ * swapUᴴ - swapUᴴ * vacNab (realL Lr) μ))
        (0, 0) (0, 0)).im ≠ 0 :=
  unimodular_not_gauge_invariant _

/-! ## §4  ★ The global cut is gauge-invariant -/

/-- ★ **The total trace is gauge-invariant**: `Tr(uAu* + u[n, u*]) = Tr A` for any unitary `u` and any `n`. -/
theorem trace_gauge_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {u A n : Matrix ι ι ℂ} (hU : u * uᴴ = 1) :
    trace (u * A * uᴴ + u * (n * uᴴ - uᴴ * n)) = trace A := by
  have hU' : uᴴ * u = 1 := mul_eq_one_comm.mp hU
  have h1 : trace (u * A * uᴴ) = trace A := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have h2 : trace (u * (n * uᴴ)) = trace n := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  have h3 : trace (u * (uᴴ * n)) = trace n := by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [trace_add, Matrix.mul_sub, trace_sub, h1, h2, h3, sub_self, add_zero]

theorem trace_trF (X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    trace (trF N X) = trace X := by
  show ∑ p, ∑ f, X (p, f) (p, f) = ∑ x, X x x
  exact (Fintype.sum_prod_type (fun x => X x x)).symm

/-- `Tr_H ψ(M) = N · Tr τ(M)`. -/
theorem trace_psi (M : Matrix (Fin N) (Fin N) AFinite) : trace (psi N M) = (N : ℂ) * trace (tau N M) := by
  rw [← trace_trF, trF_psi, trace_kronecker, trace_one, Fintype.card_fin, mul_comm]

/-- The constant central colour mode `1_N ⊗ (0, 0, i·1₃)`: the condensed direction of prereg §12. -/
noncomputable def centralColour (N : ℕ) : Matrix (Fin N) (Fin N) AFinite :=
  diagonal fun _ => ((0, 0, Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite)

/-- ★ **Vacuity witness**: the global cut is not automatic. The constant central colour mode has `Tr_H = 12 i N²`. -/
theorem trace_psi_centralColour : trace (psi N (centralColour N)) = 12 * Complex.I * N * N := by
  have ht : tau N (centralColour N) = diagonal fun _ => 12 * Complex.I := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [tau, centralColour, LinearMap.mapMatrix_apply, Matrix.map_apply, diagonal_apply_eq]
      show trace (piF ((0, 0, Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) : AFinite)) = _
      exact trace_piF_colourScalar _
    · simp [tau, centralColour, LinearMap.mapMatrix_apply, diagonal_apply_ne _ hij]
  rw [trace_psi, ht, trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At `N = 1` the local cut is the global one. -/
theorem trF_one_eq_zero_iff (A : Matrix ((Fin 1 × Fin 1) × Fin 32) ((Fin 1 × Fin 1) × Fin 32) ℂ) :
    trF 1 A = 0 ↔ trace A = 0 := by
  have h : ∀ p q : Fin 1 × Fin 1, trF 1 A p q = trace A := by
    intro p q
    rw [Subsingleton.elim q p, ← trace_trF, Matrix.trace, Fintype.sum_subsingleton _ p]
    rfl
  constructor
  · intro h0; rw [← h (0, 0) (0, 0), h0]; rfl
  · intro h0; ext p q; rw [h, h0]; rfl

/-- ★ **At `N = 1` the local cut is gauge-invariant**, as on a commutative base. -/
theorem unimodular_gauge_invariant_one {u A n : Matrix ((Fin 1 × Fin 1) × Fin 32) ((Fin 1 × Fin 1) × Fin 32) ℂ}
    (hU : u * uᴴ = 1) (hA : trF 1 A = 0) : trF 1 (u * A * uᴴ + u * (n * uᴴ - uᴴ * n)) = 0 := by
  rw [trF_one_eq_zero_iff, trace_gauge_invariant hU, ← trF_one_eq_zero_iff]
  exact hA

end CCM.Fuzzy
