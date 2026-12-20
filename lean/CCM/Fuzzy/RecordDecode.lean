import CCM.Fuzzy.RecordFrame
import CCM.Fuzzy.ModelBridge

/-!
# Decoding a real record into Lean (harness: product membership)

A real record (`model/spectral/record_real.py`, format `ccm-fuzzy-real-record/1`) stores, per direction μ:
`L_μ` above the diagonal, `A_μ` as coordinates in the bases `upper` (each pair i < j) and `diag` (each i), and `τ_μ`
(i ≤ j); once: θ and the doublet φ. It *defines* the fields by
`M_ij = Σ c_r·upper_r + τ_ij·w` (i < j), `M_ii = Σ d_r·diag_r + τ_ii·w`, `M_ji = −★M_ij`,
`∇_μ = ad(L_μ) ⊗ 1 + ψ(M) + Jψ(M)J⁻¹`, `Φ = 1 ⊗ D_F(θ) + H(φ) + JH(φ)J⁻¹`.

This file is that definition in Lean, over the generators of `RecordFrame.lean`, where `piTriples_eq` identifies
them with the model's π_F matrices. The record's θ is `modelOp θ` (`ModelBasis.lean`), and its φ coordinates are
`(re, i, j, k)` over the generators 2–5 (`gen 2` to `gen 5` are the quaternion units). Its `Ω` is `omegaQ`: by
`oneForm_F`, `π_F(1_ℂ)[D_F, π_F(q)] = Ω(q, 0)` and `π_F(1_ℍ)[D_F, π_F(−q)] = Ω(0, q)`, the definition `record_real.py`
states.

* `vecAF`, `starVec`: elements of `A_F` from generator coordinates, and `★` on coordinates (`star_vecAF`);
  `traceT_vecAF`: the trace from the table.
* ★★ `recM_mem`: for **every** choice of coordinates, the decoded `M` is skew with `Re τ(M) = 0` (the record's cut).
  `tau_recM`: `Tr_{H_F} A = i·τ` on and above the diagonal, as the record states.
* `psi_even`, `higgsReal_odd`: carrier elements are even, Higgs-carrier elements odd.
* ★★ `RealRecord.admissible`: every record's (∇, Φ) is an admissible field configuration, so `RealRecord.datum` is an
  even real datum of KO-dimension 2. A per-record verdict instantiates these at the record's exact numbers.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  Generator coordinates -/

/-- The element of `A_F` with generator coordinates `v`. -/
noncomputable def vecAF (v : Fin 24 → ℚ) : AFinite := ∑ k, ((v k : ℚ) : ℝ) • gen k

/-- `★` in generator coordinates (`RealFrame.star_vec`). -/
def starVec (v : Fin 24 → ℚ) : Fin 24 → ℚ := fun l => sgn (perm l) * v (perm l)

theorem vecAF_neg (v : Fin 24 → ℚ) : vecAF (-v) = -vecAF v := by
  simp only [vecAF, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.neg_apply, Rat.cast_neg]
  exact neg_smul ((v k : ℚ) : ℝ) (gen k)

theorem star_vecAF (v : Fin 24 → ℚ) : star (vecAF v) = vecAF (starVec v) := by
  let e : Equiv.Perm (Fin 24) := Function.Involutive.toPerm perm perm_perm
  have hs : star (vecAF v) = ∑ k, ((v k : ℚ) : ℝ) • (((sgn k : ℚ) : ℝ) • gen (perm k)) := by
    simp only [vecAF, star_sum, star_smul, star_trivial, star_gen]
  rw [hs, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun l _ => ?_
  show ((v (perm l) : ℚ) : ℝ) • (((sgn (perm l) : ℚ) : ℝ) • gen (perm (perm l))) = _
  rw [perm_perm, smul_smul, starVec]
  push_cast; ring_nf

theorem traceT_vecAF (v : Fin 24 → ℚ) :
    traceT (vecAF v) = ⟨((∑ k, v k * tRe k : ℚ) : ℝ), ((∑ k, v k * tIm k : ℚ) : ℝ)⟩ := by
  simp only [vecAF, map_sum, map_smul, traceT_gen]
  apply Complex.ext <;> simp [Complex.real_smul]

/-! ## §2  The decoder -/

/-- Coordinates of an off-diagonal entry: `Σ c_r·upper_r + t·w`. -/
def upEntry (c : Fin 22 → ℚ) (t : ℚ) : Fin 24 → ℚ := fun k => ∑ r, c r * upperVec r k + t * wVec k

/-- Coordinates of a diagonal entry: `Σ d_r·diag_r + t·w`. -/
def dgEntry (d : Fin 12 → ℚ) (t : ℚ) : Fin 24 → ℚ := fun k => ∑ r, d r * diagVec r k + t * wVec k

theorem upEntry_trace (c : Fin 22 → ℚ) (t : ℚ) :
    (∑ k, upEntry c t k * tRe k) = 0 ∧ (∑ k, upEntry c t k * tIm k) = t := by
  simp only [upEntry, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => c y * (upperVec y x * tIm x))]
  simp only [← Finset.mul_sum, upperVec_tRe, upperVec_tIm, wVec_tRe, wVec_tIm]
  simp

theorem dgEntry_trace (d : Fin 12 → ℚ) (t : ℚ) :
    (∑ k, dgEntry d t k * tRe k) = 0 ∧ (∑ k, dgEntry d t k * tIm k) = t := by
  simp only [dgEntry, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x y => d y * (diagVec y x * tIm x))]
  simp only [← Finset.mul_sum, diagVec_tRe, diagVec_tIm, wVec_tRe, wVec_tIm]
  simp

theorem dgEntry_skew (d : Fin 12 → ℚ) (t : ℚ) : starVec (dgEntry d t) = -dgEntry d t := by
  funext l
  simp only [starVec, dgEntry, Pi.neg_apply, mul_add, Finset.mul_sum]
  have h1 : ∀ r, sgn (perm l) * (d r * diagVec r (perm l)) = -(d r * diagVec r l) := fun r => by
    rw [mul_left_comm, diagVec_skew r l]; ring
  have h2 : sgn (perm l) * (t * wVec (perm l)) = -(t * wVec l) := by rw [mul_left_comm, wVec_skew l]; ring
  simp only [h1, h2, Finset.sum_neg_distrib]; ring

theorem traceT_vecAF_upEntry (c : Fin 22 → ℚ) (t : ℚ) : traceT (vecAF (upEntry c t)) = Complex.I * (t : ℝ) := by
  rw [traceT_vecAF, (upEntry_trace c t).1, (upEntry_trace c t).2]
  apply Complex.ext <;> simp

theorem traceT_vecAF_dgEntry (d : Fin 12 → ℚ) (t : ℚ) : traceT (vecAF (dgEntry d t)) = Complex.I * (t : ℝ) := by
  rw [traceT_vecAF, (dgEntry_trace d t).1, (dgEntry_trace d t).2]
  apply Complex.ext <;> simp

/-- The record's `M ∈ M_N(A_F)` for one direction (`record_real.matrices_M`). -/
noncomputable def recM (up : Fin N → Fin N → Fin 22 → ℚ) (dg : Fin N → Fin 12 → ℚ) (τ : Fin N → Fin N → ℚ) :
    Matrix (Fin N) (Fin N) AFinite := fun i j =>
  if i < j then vecAF (upEntry (up i j) (τ i j))
  else if i = j then vecAF (dgEntry (dg i) (τ i i))
  else -star (vecAF (upEntry (up j i) (τ j i)))

theorem recM_skew (up : Fin N → Fin N → Fin 22 → ℚ) (dg : Fin N → Fin 12 → ℚ) (τ : Fin N → Fin N → ℚ) :
    recM up dg τ ∈ skewSub (Matrix (Fin N) (Fin N) AFinite) := by
  rw [mem_skewSub]
  ext i j : 1
  simp only [Matrix.star_apply, Matrix.neg_apply, recM]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (not_lt.2 h.le), if_neg (Ne.symm h.ne), if_pos h, star_neg, star_star]
  · rw [if_neg (lt_irrefl _), if_pos rfl, star_vecAF, dgEntry_skew, vecAF_neg]
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_neg h.ne', neg_neg]

/-- ★ **The record's `Tr_{H_F} A = i·τ`**, on and above the diagonal. -/
theorem tau_recM (up : Fin N → Fin N → Fin 22 → ℚ) (dg : Fin N → Fin 12 → ℚ) (τ : Fin N → Fin N → ℚ) {i j : Fin N}
    (hij : i ≤ j) : tau N (recM up dg τ) i j = Complex.I * (τ i j : ℝ) := by
  show traceT (recM up dg τ i j) = _
  rcases hij.lt_or_eq with h | rfl
  · simp only [recM, if_pos h]; exact traceT_vecAF_upEntry _ _
  · simp only [recM, if_neg (lt_irrefl _)]; exact traceT_vecAF_dgEntry _ _

/-- ★★ **Every record decodes into the record's cut**: `M` skew with `Re τ(M) = 0`, for any coordinates. -/
theorem recM_mem (up : Fin N → Fin N → Fin 22 → ℚ) (dg : Fin N → Fin 12 → ℚ) (τ : Fin N → Fin N → ℚ) :
    recM up dg τ ∈ recCut N := by
  refine ⟨recM_skew up dg τ, fun i j => ?_⟩
  rcases le_or_gt i j with h | h
  · rw [tau_recM up dg τ h]; simp
  · show (traceT (recM up dg τ i j)).re = 0
    simp only [recM, if_neg (not_lt.2 h.le), if_neg h.ne', map_neg, traceT_star, traceT_vecAF_upEntry]
    simp

/-! ## §3  Parity of the carriers -/

theorem psi_even (M : Matrix (Fin N) (Fin N) AFinite) : (fiberMF N).G * psi N M = psi N M * (fiberMF N).G := by
  show ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF) * (∑ i, ∑ j, pM (single i j 1) (M i j)) =
    (∑ i, ∑ j, pM (single i j 1) (M i j)) * ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF)
  simp only [Finset.mul_sum, Finset.sum_mul, pM, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, fmat_even]

theorem realAlg_even {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ realAlg N) :
    (fiberMF N).G * x = x * (fiberMF N).G := by
  obtain ⟨M, rfl⟩ := hx; exact psi_even M

/-- Elements of the real Higgs carrier are odd. -/
theorem higgsReal_odd {D : HFGen →ₗ[ℝ] HFGen} (hD : IsCCMDirac D)
    {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsReal N D) :
    (fiberMF N).G * H + H * (fiberMF N).G = 0 := by
  set G := (fiberMF N).G
  have hΦ : G * vacPhi N D = -(vacPhi N D * G) := eq_neg_of_add_eq_zero_left (by
    show ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ GF) * (1 ⊗ₖ fmat D) + (1 ⊗ₖ fmat D) * (1 ⊗ₖ GF) = 0
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, ← kronecker_add, GF_fmat_anticomm hD,
      kronecker_zero])
  induction hH using Submodule.span_induction with
  | mem H hH' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hH'
    have hxG : G * x = x * G := realAlg_even hx
    have hyG : G * y = y * G := realAlg_even hy
    have hx2 : ∀ r, G * (x * r) = x * (G * r) := fun r => by rw [← Matrix.mul_assoc, hxG, Matrix.mul_assoc]
    have hy2 : ∀ r, G * (y * r) = y * (G * r) := fun r => by rw [← Matrix.mul_assoc, hyG, Matrix.mul_assoc]
    have hΦ2 : ∀ r, G * (vacPhi N D * r) = -(vacPhi N D * (G * r)) := fun r => by
      rw [← Matrix.mul_assoc, hΦ, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hx2, hy2, hΦ2, hyG, hΦ, Matrix.mul_neg]
    abel
  | zero => simp
  | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, ha, hb, add_zero]
  | smul c a _ ha => rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ha, smul_zero]

/-! ## §4  ★★ Records -/

/-- A real record's exact data at matrix size `N`. -/
structure RealRecord (N : ℕ) where
  θ : Fin 10 → ℚ
  L : Fin 4 → Fin N → Fin N → ℚ
  up : Fin 4 → Fin N → Fin N → Fin 22 → ℚ
  dg : Fin 4 → Fin N → Fin 12 → ℚ
  τ : Fin 4 → Fin N → Fin N → ℚ
  φ : Fin N → Fin N → Fin 4 → ℚ

namespace RealRecord
variable (r : RealRecord N)

/-- `θ` as a real vector (`modelOp`'s argument). -/
noncomputable def theta : Fin 10 → ℝ := fun k => (r.θ k : ℝ)

/-- `L_μ`, real antisymmetric, from the entries above the diagonal. -/
noncomputable def Lmat : Fin 4 → Matrix (Fin N) (Fin N) ℝ := fun μ i j =>
  if i < j then (r.L μ i j : ℝ) else if j < i then -(r.L μ j i : ℝ) else 0

/-- The doublet φ ∈ M_N(ℝ) ⊗ ℍ, coordinates (re, i, j, k). -/
noncomputable def phi : Matrix (Fin N) (Fin N) (Quaternion ℝ) := fun i j =>
  ⟨(r.φ i j 0 : ℝ), (r.φ i j 1 : ℝ), (r.φ i j 2 : ℝ), (r.φ i j 3 : ℝ)⟩

noncomputable def M (μ : Fin 4) : Matrix (Fin N) (Fin N) AFinite := recM (r.up μ) (r.dg μ) (r.τ μ)

/-- `∇_μ = ad(L_μ) ⊗ 1 + ψ(M_μ) + Jψ(M_μ)J⁻¹`. -/
noncomputable def nab : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ := fun μ =>
  vacNab (realL r.Lmat) μ + psi N (r.M μ) + (fiberMF N).jF (psi N (r.M μ))

/-- `Φ = 1 ⊗ D_F(θ) + H(φ) + JH(φ)J⁻¹`. -/
noncomputable def Phi : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  vacPhi N (modelOp r.theta) + higgsPhi N (yukawaOfTheta r.theta) r.phi +
    (fiberMF N).jF (higgsPhi N (yukawaOfTheta r.theta) r.phi)

theorem Lmat_antisymm (μ : Fin 4) : (r.Lmat μ)ᵀ = -r.Lmat μ := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, Lmat]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h]
  · simp
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h, neg_neg]

theorem M_mem (μ : Fin 4) : r.M μ ∈ recCut N := recM_mem _ _ _

/-- ★★ **Every record is an admissible field configuration.** -/
theorem admissible : (fiberMF N).Fields r.nab r.Phi := by
  have hD := isCCMDirac_modelOp r.theta
  have hH := (higgsPhi_model (N := N) r.theta).1 r.phi
  exact (vacFields (realL r.Lmat) (realL_anti r.Lmat_antisymm) hD).fluct (fun μ => psi N (r.M μ))
    (fun μ => by
      have := psi_mem_skew (r.M_mem μ).1
      rwa [mem_skewSub, star_eq_conjTranspose] at this)
    (fun μ => psi_even _) _ hH.2 (higgsReal_odd hD hH.1)

/-- ★★ **The record's operator** `D_A = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ`, an even real datum of KO-dimension 2. -/
noncomputable def datum : RealEvenData (Fin 4 × ((Fin N × Fin N) × Fin 32)) :=
  cliffordData (fiberMF N) r.nab r.Phi r.admissible

theorem datum_D : r.datum.D = cliffD r.nab r.Phi := rfl

theorem datum_signs : r.datum.ε = -1 ∧ r.datum.ε' = 1 ∧ r.datum.ε'' = -1 := ⟨rfl, rfl, rfl⟩

end RealRecord

end CCM.Fuzzy
