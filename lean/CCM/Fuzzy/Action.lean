import CCM.Fuzzy.Clifford

/-!
# The spectral action of a Clifford-form Dirac operator splits into sectors (link 5, `§11 P3`)

For `D = Σ_μ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ` on `V ⊗ K` (any fiber `K`, any `∇_μ`, `Φ`):

    D² = 1 ⊗ (Φ² − Σ ∇_μ²) + Σ_{μ<ν} γ^μγ^ν ⊗ [∇_μ, ∇_ν] + Σ_μ γ^μγ_B ⊗ [∇_μ, Φ]           (`cliffD_sq`)

and the eleven Clifford elements are trace-orthogonal (`trace_cl_mul`, `Tr = ±4 δ`), so

    Tr D⁴ = 4 Tr(Φ² − Σ∇²)² − 4 Σ_{μ<ν} Tr [∇_μ,∇_ν]² + 4 Σ_μ Tr [∇_μ,Φ]²,   Tr D² = 4 Tr(Φ² − Σ∇²).

For anti-Hermitian `∇_μ` and Hermitian `Φ` the three terms are `‖·‖²` (Frobenius): the (Laplacian + potential)²,
Yang–Mills and Higgs-kinetic sectors of `fuzzy.sector_terms`, exactly (`trace_four_norms`). Vacuity witness: the
Yang–Mills sector vanishes only when every curvature `[∇_μ, ∇_ν]` does (`ym_eq_zero_iff`).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace CCM.Fuzzy

local macro "m4" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [gam, gamB, Matrix.mul_apply, Fin.sum_univ_four]))

/-! ## §1  The eleven Clifford elements of `D²` -/

/-- `1, γ^μγ^ν (μ < ν), γ^μγ_B`. -/
noncomputable def cl : Fin 11 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![1, gam 0 * gam 1, gam 0 * gam 2, gam 0 * gam 3, gam 1 * gam 2, gam 1 * gam 3, gam 2 * gam 3,
    gam 0 * gamB, gam 1 * gamB, gam 2 * gamB, gam 3 * gamB]

/-- `Tr (c_I)²`. -/
def clS : Fin 11 → ℂ := ![4, -4, -4, -4, -4, -4, -4, 4, 4, 4, 4]

theorem g01 : gam 0 * gam 1 = !![(-Complex.I), 0, 0, 0; 0, (-Complex.I), 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, Complex.I] := by m4
theorem g02 : gam 0 * gam 2 = !![0, 0, 0, 1; 0, 0, 1, 0; 0, (-1), 0, 0; (-1), 0, 0, 0] := by m4
theorem g03 : gam 0 * gam 3 = !![0, 0, 0, (-Complex.I); 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; (-Complex.I), 0, 0, 0] := by m4
theorem g12 : gam 1 * gam 2 = !![0, 0, 0, (-Complex.I); 0, 0, (-Complex.I), 0; 0, (-Complex.I), 0, 0; (-Complex.I), 0, 0, 0] := by m4
theorem g13 : gam 1 * gam 3 = !![0, 0, 0, (-1); 0, 0, 1, 0; 0, (-1), 0, 0; 1, 0, 0, 0] := by m4
theorem g23 : gam 2 * gam 3 = !![(-Complex.I), 0, 0, 0; 0, Complex.I, 0, 0; 0, 0, (-Complex.I), 0; 0, 0, 0, Complex.I] := by m4
theorem g0B : gam 0 * gamB = !![0, 0, Complex.I, 0; 0, 0, 0, (-Complex.I); (-Complex.I), 0, 0, 0; 0, Complex.I, 0, 0] := by m4
theorem g1B : gam 1 * gamB = !![0, 0, 1, 0; 0, 0, 0, (-1); 1, 0, 0, 0; 0, (-1), 0, 0] := by m4
theorem g2B : gam 2 * gamB = !![0, Complex.I, 0, 0; (-Complex.I), 0, 0, 0; 0, 0, 0, Complex.I; 0, 0, (-Complex.I), 0] := by m4
theorem g3B : gam 3 * gamB = !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by m4

/-- ★ **Trace orthogonality** of the eleven elements. -/
theorem trace_cl_mul (I J : Fin 11) : trace (cl I * cl J) = if I = J then clS I else 0 := by
  fin_cases I <;> fin_cases J <;>
    simp [cl, clS, g01, g02, g03, g12, g13, g23, g0B, g1B, g2B, g3B, trace, Matrix.mul_apply, Fin.sum_univ_four] <;>
    norm_num

theorem trace_cl (I : Fin 11) : trace (cl I) = if I = 0 then 4 else 0 := by
  have := trace_cl_mul I 0
  simp only [show cl 0 = 1 from rfl, Matrix.mul_one] at this
  rw [this]; split_ifs <;> simp_all [clS]

theorem gam_swap10 : gam 1 * gam 0 = -(gam 0 * gam 1) := by m4
theorem gam_swap20 : gam 2 * gam 0 = -(gam 0 * gam 2) := by m4
theorem gam_swap30 : gam 3 * gam 0 = -(gam 0 * gam 3) := by m4
theorem gam_swap21 : gam 2 * gam 1 = -(gam 1 * gam 2) := by m4
theorem gam_swap31 : gam 3 * gam 1 = -(gam 1 * gam 3) := by m4
theorem gam_swap32 : gam 3 * gam 2 = -(gam 2 * gam 3) := by m4
theorem gamB_gam (μ : Fin 4) : gamB * gam μ = -(gam μ * gamB) := eq_neg_of_add_eq_zero_left (gamB_anticomm μ)

/-! ## §2  `D²` -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ)

/-- `Φ² − Σ ∇_μ²`: Laplacian plus potential. -/
noncomputable def lap : Matrix κ κ ℂ := Φ * Φ - ∑ μ, nab μ * nab μ
/-- `[∇_μ, ∇_ν]`: curvature. -/
noncomputable def curv (μ ν : Fin 4) : Matrix κ κ ℂ := nab μ * nab ν - nab ν * nab μ
/-- `[∇_μ, Φ]`: covariant derivative of the Higgs. -/
noncomputable def hkin (μ : Fin 4) : Matrix κ κ ℂ := nab μ * Φ - Φ * nab μ

/-- The fiber coefficients of `D²` in the basis `cl`. -/
noncomputable def sqT : Fin 11 → Matrix κ κ ℂ :=
  ![lap nab Φ, curv nab 0 1, curv nab 0 2, curv nab 0 3, curv nab 1 2, curv nab 1 3, curv nab 2 3,
    hkin nab Φ 0, hkin nab Φ 1, hkin nab Φ 2, hkin nab Φ 3]

/-- ★ **`D² = Σ_I c_I ⊗ X_I`.** -/
theorem cliffD_sq : cliffD nab Φ * cliffD nab Φ = ∑ I, cl I ⊗ₖ sqT nab Φ I := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cl, sqT, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp only [cliffD, lap, curv, hkin, Fin.sum_univ_four, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul,
    gam_sq, gam_swap10, gam_swap20, gam_swap30, gam_swap21, gam_swap31, gam_swap32, gamB_gam, gamB_sq,
    kron_neg_left, kron_sub_right, kronecker_add]
  abel

/-! ## §3  The traces -/

theorem trace_cliffD_sq : trace (cliffD nab Φ * cliffD nab Φ) = 4 * trace (lap nab Φ) := by
  rw [cliffD_sq, trace_sum]
  simp only [trace_kronecker, trace_cl, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- ★★ **`Tr D⁴` in the eleven sectors.** -/
theorem trace_cliffD_four :
    trace (cliffD nab Φ * cliffD nab Φ * (cliffD nab Φ * cliffD nab Φ)) =
      ∑ I, clS I * trace (sqT nab Φ I * sqT nab Φ I) := by
  rw [cliffD_sq, Finset.sum_mul_sum, trace_sum]
  simp only [trace_sum, ← mul_kronecker_mul, trace_kronecker, trace_cl_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The Yang–Mills sum over `μ < ν`. -/
def ymSum (f : Fin 4 → Fin 4 → ℂ) : ℂ := f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3

/-- ★★ **The three sectors.** `Tr D⁴ = 4 Tr(lap²) − 4 Σ_{μ<ν} Tr F_μν² + 4 Σ_μ Tr [∇_μ,Φ]²`, for any fields. -/
theorem trace_four_sectors :
    trace (cliffD nab Φ * cliffD nab Φ * (cliffD nab Φ * cliffD nab Φ)) =
      4 * trace (lap nab Φ * lap nab Φ) - 4 * ymSum (fun μ ν => trace (curv nab μ ν * curv nab μ ν)) +
        4 * ∑ μ, trace (hkin nab Φ μ * hkin nab Φ μ) := by
  rw [trace_cliffD_four]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, clS, sqT, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (Fin.succ 2 : Fin 4) = 3 from rfl, Fin.sum_univ_four, ymSum]
  ring

variable {nab Φ}

theorem lap_conjTranspose (hn : ∀ μ, (nab μ)ᴴ = -nab μ) (hΦ : Φᴴ = Φ) : (lap nab Φ)ᴴ = lap nab Φ := by
  simp only [lap, conjTranspose_sub, conjTranspose_mul, conjTranspose_sum, hn, hΦ, neg_mul_neg]

theorem curv_conjTranspose (hn : ∀ μ, (nab μ)ᴴ = -nab μ) (μ ν : Fin 4) : (curv nab μ ν)ᴴ = -curv nab μ ν := by
  simp only [curv, conjTranspose_sub, conjTranspose_mul, hn, neg_mul_neg, neg_sub]

theorem hkin_conjTranspose (hn : ∀ μ, (nab μ)ᴴ = -nab μ) (hΦ : Φᴴ = Φ) (μ : Fin 4) :
    (hkin nab Φ μ)ᴴ = hkin nab Φ μ := by
  simp only [hkin, conjTranspose_sub, conjTranspose_mul, hn, hΦ, mul_neg, neg_mul, sub_neg_eq_add]; abel

/-- `‖X‖² = Tr X*X` (Frobenius). -/
noncomputable def nsq {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : ℂ := trace (Xᴴ * X)

/-- ★★★ **The sector identity of `fuzzy.sector_terms`.** For anti-Hermitian `∇_μ` and Hermitian `Φ`,
`Tr D⁴ = 4 (‖lap‖² + Σ_{μ<ν} ‖F_μν‖² + Σ_μ ‖[∇_μ, Φ]‖²)` and `Tr D² = 4 Tr lap`. -/
theorem trace_four_norms (hn : ∀ μ, (nab μ)ᴴ = -nab μ) (hΦ : Φᴴ = Φ) :
    trace (cliffD nab Φ * cliffD nab Φ * (cliffD nab Φ * cliffD nab Φ)) =
      4 * (nsq (lap nab Φ) + ymSum (fun μ ν => nsq (curv nab μ ν)) + ∑ μ, nsq (hkin nab Φ μ)) := by
  rw [trace_four_sectors]
  simp only [nsq, lap_conjTranspose hn hΦ, curv_conjTranspose hn, hkin_conjTranspose hn hΦ, neg_mul, trace_neg,
    ymSum]
  ring

/-- Vacuity witness: the Yang–Mills sector vanishes exactly when every curvature does. -/
theorem ym_eq_zero_iff :
    ymSum (fun μ ν => nsq (curv nab μ ν)) = 0 ↔
      curv nab 0 1 = 0 ∧ curv nab 0 2 = 0 ∧ curv nab 0 3 = 0 ∧ curv nab 1 2 = 0 ∧ curv nab 1 3 = 0 ∧
        curv nab 2 3 = 0 := by
  have hn : ∀ X : Matrix κ κ ℂ, 0 ≤ nsq X := fun X => by
    rw [nsq, ← star_vec_dotProduct_vec]; exact dotProduct_star_self_nonneg _
  have hz : ∀ X : Matrix κ κ ℂ, nsq X = 0 ↔ X = 0 := fun X => trace_conjTranspose_mul_self_eq_zero_iff
  simp only [ymSum]
  constructor
  · intro h
    have a1 := hn (curv nab 0 1); have a2 := hn (curv nab 0 2); have a3 := hn (curv nab 0 3)
    have a4 := hn (curv nab 1 2); have a5 := hn (curv nab 1 3); have a6 := hn (curv nab 2 3)
    have s2 := add_nonneg a1 a2; have s3 := add_nonneg s2 a3; have s4 := add_nonneg s3 a4
    have s5 := add_nonneg s4 a5
    obtain ⟨h5, e6⟩ := (add_eq_zero_iff_of_nonneg s5 a6).1 h
    obtain ⟨h4, e5⟩ := (add_eq_zero_iff_of_nonneg s4 a5).1 h5
    obtain ⟨h3, e4⟩ := (add_eq_zero_iff_of_nonneg s3 a4).1 h4
    obtain ⟨h2, e3⟩ := (add_eq_zero_iff_of_nonneg s2 a3).1 h3
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg a1 a2).1 h2
    exact ⟨(hz _).1 e1, (hz _).1 e2, (hz _).1 e3, (hz _).1 e4, (hz _).1 e5, (hz _).1 e6⟩
  · rintro ⟨e1, e2, e3, e4, e5, e6⟩
    simp [nsq, e1, e2, e3, e4, e5, e6]

end CCM.Fuzzy
