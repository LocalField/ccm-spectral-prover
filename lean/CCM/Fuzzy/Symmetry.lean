import CCM.Fuzzy.Action

/-!
# Two symmetries of the spectral action (link 5; pre-registration amendment 2026-10-30)

§1, O(4). By `trace_four_sectors`, `Tr D⁴` and `Tr D²` of `D = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ` depend on `∇` only through
`Σ_μ ∇_μ²`, the curvatures and the Higgs-kinetic terms. All three are invariant under `∇_μ ↦ Σ_ν R_μν ∇_ν` for any `R`
with `Rᵀ R = 1` (the identity is bilinear, so no Hermiticity is used). Hence the action `S = Tr D⁴ + g Tr D²` is
O(4)-invariant (`action_rot`), including `∇ ↦ −∇` (`action_neg`). For a real orthogonal `R`, rotated anti-Hermitian
fields are anti-Hermitian (`rot_conjTranspose`), and since `∇_μ` is linear in `(L_μ, A_μ)` the rotation acts on the
configuration space. Vacuity witness: a non-orthogonal `R = 2·1` changes `Tr D²` (`rot_scale_witness`). `D` itself is
not invariant, only its traces: O(4) is a symmetry of the ensemble, not of a configuration.

§2, the vacuum slice. With `∇_μ = B_μ ⊗ 1_F` and `Φ = 1 ⊗ F`, the product at `A = H = 0` (`B_μ = ad(L_μ)`,
`F = D_F(θ)`), and `D_B = Σ γ^μ ⊗ B_μ` (`d_B = 4|κ_B|`, `d_F = |κ_F|`):

    Tr D² = d_F Tr D_B² + d_B Tr F²,     Tr D⁴ = d_F Tr D_B⁴ + 2 Tr D_B² Tr F² + d_B Tr F⁴

(`trace_two_factor`, `trace_four_factor`), so

    S_g(D) = d_F (Tr D_B⁴ + (g + 2 Tr F²/d_F) Tr D_B²) + d_B (g Tr F² + Tr F⁴)           (`action_factor`).

On this slice θ enters the base ensemble only through `Tr D_F²`. Rescaling `D_B = d_F^{-1/4} D̃` turns the bracket into
the commutator-only (0,4) ensemble at `g′ = √d_F·g + 2 Tr D_F²/√d_F`; the rescaling is a statement about the measure and
stays in the docs. `vac_action_factor` is the model's case (`d_F = 32`, `d_B = 4N²`).
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-- The polynomial spectral action `Tr D⁴ + g Tr D²`. -/
noncomputable def specAction {ι : Type*} [Fintype ι] (g : ℂ) (D : Matrix ι ι ℂ) : ℂ :=
  trace (D * D * (D * D)) + g * trace (D * D)

/-! ## §1  O(4) -/

section Rot
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `∇_μ ↦ Σ_ν R_μν ∇_ν`. -/
noncomputable def rot (R : Matrix (Fin 4) (Fin 4) ℂ) (nab : Fin 4 → Matrix κ κ ℂ) (μ : Fin 4) : Matrix κ κ ℂ :=
  ∑ ν, R μ ν • nab ν

theorem prod_expand {ι : Type*} [Fintype ι] (c d : ι → ℂ) (X : ι → Matrix κ κ ℂ) :
    (∑ a, c a • X a) * (∑ b, d b • X b) = ∑ a, ∑ b, (c a * d b) • (X a * X b) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- An orthogonal change of basis preserves `Σ_i X_i X_i`. -/
theorem sum_mul_self_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) (hQ : Qᵀ * Q = 1)
    (X : ι → Matrix κ κ ℂ) :
    ∑ i, (∑ j, Q i j • X j) * (∑ k, Q i k • X k) = ∑ j, X j * X j := by
  have h : ∀ j k, ∑ i, Q i j * Q i k = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun hQ j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [prod_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {R : Matrix (Fin 4) (Fin 4) ℂ} {nab : Fin 4 → Matrix κ κ ℂ} {Φ : Matrix κ κ ℂ}

theorem lap_rot (hR : Rᵀ * R = 1) : lap (rot R nab) Φ = lap nab Φ := by
  simp only [lap, rot]; rw [sum_mul_self_orth R hR nab]

theorem hkin_rot (μ : Fin 4) : hkin (rot R nab) Φ μ = ∑ ν, R μ ν • hkin nab Φ ν := by
  simp only [hkin, rot, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
    Finset.sum_sub_distrib]

theorem curv_rot (μ ν : Fin 4) :
    curv (rot R nab) μ ν = ∑ p : Fin 4 × Fin 4, (R ⊗ₖ R) (μ, ν) p • curv nab p.1 p.2 := by
  simp only [curv, rot]
  rw [prod_expand, prod_expand, Fintype.sum_prod_type, Finset.sum_comm (f := fun a b => (R ν a * R μ b) • (nab a * nab b)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [kroneckerMap_apply, smul_sub, mul_comm (R ν b)]

theorem kron_orth (hR : Rᵀ * R = 1) : (R ⊗ₖ R)ᵀ * (R ⊗ₖ R) = 1 := by
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, hR, one_kronecker_one]

/-- `Σ_{μ<ν} f μ ν` is half the full double sum when `f` is symmetric with zero diagonal. -/
theorem two_ymSum {f : Fin 4 → Fin 4 → ℂ} (hd : ∀ μ, f μ μ = 0) (hs : ∀ μ ν, f ν μ = f μ ν) :
    2 * ymSum f = ∑ μ, ∑ ν, f μ ν := by
  simp only [ymSum, Fin.sum_univ_four, hd]
  rw [hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]; ring

theorem two_ymSum_curv (nab : Fin 4 → Matrix κ κ ℂ) :
    2 * ymSum (fun μ ν => trace (curv nab μ ν * curv nab μ ν)) =
      trace (∑ p : Fin 4 × Fin 4, curv nab p.1 p.2 * curv nab p.1 p.2) := by
  rw [two_ymSum (fun μ => by simp [curv]) (fun μ ν => by
    rw [show curv nab ν μ = -curv nab μ ν by simp [curv]]; simp), trace_sum, Fintype.sum_prod_type]

theorem ymSum_rot (hR : Rᵀ * R = 1) :
    ymSum (fun μ ν => trace (curv (rot R nab) μ ν * curv (rot R nab) μ ν)) =
      ymSum (fun μ ν => trace (curv nab μ ν * curv nab μ ν)) := by
  have h := two_ymSum_curv (rot R nab)
  rw [show (∑ p : Fin 4 × Fin 4, curv (rot R nab) p.1 p.2 * curv (rot R nab) p.1 p.2) =
      ∑ p : Fin 4 × Fin 4, (∑ q, (R ⊗ₖ R) p q • curv nab q.1 q.2) * (∑ q, (R ⊗ₖ R) p q • curv nab q.1 q.2) from
      Finset.sum_congr rfl fun p _ => by rw [curv_rot]] at h
  rw [sum_mul_self_orth (R ⊗ₖ R) (kron_orth hR) (fun q => curv nab q.1 q.2), ← two_ymSum_curv nab] at h
  exact mul_left_cancel₀ two_ne_zero h

theorem hkin_sum_rot (hR : Rᵀ * R = 1) :
    ∑ μ, trace (hkin (rot R nab) Φ μ * hkin (rot R nab) Φ μ) = ∑ μ, trace (hkin nab Φ μ * hkin nab Φ μ) := by
  simp only [← trace_sum, hkin_rot]; rw [sum_mul_self_orth R hR]

/-- ★ **`Tr D⁴` is O(4)-invariant.** -/
theorem trace_four_rot (hR : Rᵀ * R = 1) :
    trace (cliffD (rot R nab) Φ * cliffD (rot R nab) Φ * (cliffD (rot R nab) Φ * cliffD (rot R nab) Φ)) =
      trace (cliffD nab Φ * cliffD nab Φ * (cliffD nab Φ * cliffD nab Φ)) := by
  rw [trace_four_sectors, trace_four_sectors, lap_rot hR, ymSum_rot hR, hkin_sum_rot hR]

theorem trace_two_rot (hR : Rᵀ * R = 1) :
    trace (cliffD (rot R nab) Φ * cliffD (rot R nab) Φ) = trace (cliffD nab Φ * cliffD nab Φ) := by
  rw [trace_cliffD_sq, trace_cliffD_sq, lap_rot hR]

/-- ★★ **The spectral action is O(4)-invariant**: `S_g(D[R∇, Φ]) = S_g(D[∇, Φ])` for every `Rᵀ R = 1`. -/
theorem action_rot (hR : Rᵀ * R = 1) (g : ℂ) :
    specAction g (cliffD (rot R nab) Φ) = specAction g (cliffD nab Φ) := by
  rw [specAction, specAction, trace_four_rot hR, trace_two_rot hR]

/-- `∇ ↦ −∇`. -/
theorem action_neg (g : ℂ) : specAction g (cliffD (fun μ => -nab μ) Φ) = specAction g (cliffD nab Φ) := by
  have e : (fun μ => -nab μ) = rot (-1) nab := funext fun μ => by
    simp [rot, Matrix.neg_apply, Matrix.one_apply, neg_smul, ite_smul, Finset.sum_neg_distrib]
  rw [e, action_rot (by rw [transpose_neg, transpose_one, neg_mul_neg, Matrix.mul_one]) g]

/-- A real orthogonal matrix as a complex one is orthogonal. -/
theorem orth_map {Rr : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rrᵀ * Rr = 1) :
    (Rr.map (↑))ᵀ * Rr.map ((↑) : ℝ → ℂ) = 1 := by
  ext i j
  have h := congrFun (congrFun hR i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply] at h ⊢
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- Real rotations keep the fields anti-Hermitian. -/
theorem rot_conjTranspose (Rr : Matrix (Fin 4) (Fin 4) ℝ) (hn : ∀ μ, (nab μ)ᴴ = -nab μ) (μ : Fin 4) :
    (rot (Rr.map (↑)) nab μ)ᴴ = -rot (Rr.map (↑)) nab μ := by
  simp only [rot, conjTranspose_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [conjTranspose_smul, hn, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, smul_neg]

end Rot

theorem rot_smul_one {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℂ) (nab : Fin 4 → Matrix κ κ ℂ) :
    rot (c • 1) nab = fun μ => c • nab μ := by
  funext μ
  simp [rot, Matrix.smul_apply, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]

/-- Vacuity witness: a non-orthogonal `R` (here `2·1`) changes `Tr D²`. -/
theorem rot_scale_witness : ∃ nab : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ,
    trace (cliffD (rot ((2 : ℂ) • 1) nab) 0 * cliffD (rot ((2 : ℂ) • 1) nab) 0) ≠ trace (cliffD nab 0 * cliffD nab 0) := by
  refine ⟨fun _ => 1, ?_⟩
  rw [rot_smul_one, trace_cliffD_sq, trace_cliffD_sq]
  simp only [lap, Matrix.zero_mul, zero_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
    Fin.sum_univ_four, trace_neg, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

/-! ## §2  The vacuum slice factorises -/

section Factor
variable {κB κF : Type*} [Fintype κB] [DecidableEq κB] [Fintype κF] [DecidableEq κF]
  (B : Fin 4 → Matrix κB κB ℂ) (F : Matrix κF κF ℂ)

theorem sum_kron_one {σ : Type*} (s : Finset σ) (f : σ → Matrix κB κB ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ (1 : Matrix κF κF ℂ) = ∑ i ∈ s, f i ⊗ₖ (1 : Matrix κF κF ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_kronecker]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_kronecker, ih]

theorem lap_factor :
    lap (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) =
      (1 : Matrix κB κB ℂ) ⊗ₖ (F * F) - (∑ μ, B μ * B μ) ⊗ₖ (1 : Matrix κF κF ℂ) := by
  simp only [lap, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sum_kron_one]

theorem curv_factor (μ ν : Fin 4) :
    curv (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) μ ν = curv B μ ν ⊗ₖ (1 : Matrix κF κF ℂ) := by
  simp only [curv, ← mul_kronecker_mul, Matrix.mul_one, kron_sub_left]

theorem hkin_factor (μ : Fin 4) :
    hkin (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) μ = 0 := by
  simp only [hkin, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, sub_self]

theorem trace_two_base : trace (cliffD B 0 * cliffD B 0) = -4 * trace (∑ μ, B μ * B μ) := by
  rw [trace_cliffD_sq]; simp [lap]

theorem trace_four_base :
    trace (cliffD B 0 * cliffD B 0 * (cliffD B 0 * cliffD B 0)) =
      4 * trace ((∑ μ, B μ * B μ) * (∑ μ, B μ * B μ)) - 4 * ymSum (fun μ ν => trace (curv B μ ν * curv B μ ν)) := by
  rw [trace_four_sectors]; simp [lap, hkin]

/-- `Tr D² = d_F Tr D_B² + d_B Tr F²`. -/
theorem trace_two_factor :
    trace (cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) *
        cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F)) =
      Fintype.card κF * trace (cliffD B 0 * cliffD B 0) + 4 * Fintype.card κB * trace (F * F) := by
  rw [trace_cliffD_sq, lap_factor, trace_sub, trace_kronecker, trace_kronecker, trace_one, trace_one, trace_two_base]
  ring

/-- `Tr D⁴ = d_F Tr D_B⁴ + 2 Tr D_B² Tr F² + d_B Tr F⁴`. -/
theorem trace_four_factor :
    trace (cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) *
        cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) *
        (cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F) *
          cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F))) =
      Fintype.card κF * trace (cliffD B 0 * cliffD B 0 * (cliffD B 0 * cliffD B 0)) +
        2 * trace (cliffD B 0 * cliffD B 0) * trace (F * F) + 4 * Fintype.card κB * trace (F * F * (F * F)) := by
  rw [trace_four_sectors, lap_factor]
  simp only [curv_factor, hkin_factor, Matrix.zero_mul, trace_zero, Finset.sum_const_zero, mul_zero, add_zero,
    Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, trace_sub, trace_kronecker,
    trace_one]
  rw [trace_four_base, trace_two_base]
  simp only [ymSum]; ring

/-- ★★ **The vacuum slice is the base ensemble at a shifted coupling.**
`S_g(D) = d_F (Tr D_B⁴ + (g + 2 Tr F²/d_F) Tr D_B²) + d_B (g Tr F² + Tr F⁴)`. -/
theorem action_factor [Nonempty κF] (g : ℂ) :
    specAction g (cliffD (fun μ => B μ ⊗ₖ (1 : Matrix κF κF ℂ)) ((1 : Matrix κB κB ℂ) ⊗ₖ F)) =
      Fintype.card κF * (trace (cliffD B 0 * cliffD B 0 * (cliffD B 0 * cliffD B 0)) +
          (g + 2 * trace (F * F) / Fintype.card κF) * trace (cliffD B 0 * cliffD B 0)) +
        4 * Fintype.card κB * (g * trace (F * F) + trace (F * F * (F * F))) := by
  have h : (Fintype.card κF : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [specAction, trace_four_factor, trace_two_factor]
  field_simp
  ring

end Factor

/-- The model's case: at `A = H = 0`, `S_g = 32 (Tr D_B⁴ + (g + 2 Tr D_F²/32) Tr D_B²) + 4N² (g Tr D_F² + Tr D_F⁴)`,
with `D_B = Σ γ^μ ⊗ ad(L_μ)` and `D_F = fmat D`. -/
theorem vac_action_factor {N : ℕ} (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (D : HFGen →ₗ[ℝ] HFGen) (g : ℂ) :
    specAction g (cliffD (vacNab L) (vacPhi N D)) =
      32 * (trace (cliffD (fun μ => adL (L μ)) 0 * cliffD (fun μ => adL (L μ)) 0 *
            (cliffD (fun μ => adL (L μ)) 0 * cliffD (fun μ => adL (L μ)) 0)) +
          (g + 2 * trace (fmat D * fmat D) / 32) * trace (cliffD (fun μ => adL (L μ)) 0 * cliffD (fun μ => adL (L μ)) 0)) +
        4 * (N * N) * (g * trace (fmat D * fmat D) + trace (fmat D * fmat D * (fmat D * fmat D))) := by
  have e := action_factor (fun μ => adL (L μ)) (fmat D) g
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at e
  exact e

end CCM.Fuzzy
