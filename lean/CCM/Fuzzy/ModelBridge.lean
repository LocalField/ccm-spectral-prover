import CCM.Fuzzy.RealHiggs
import CCM.Fuzzy.UnimodularGauge
import CCM.Fuzzy.Symmetry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lean referents for the model's coordinates, sampler and constant-mode reduction (real form)

Three statements the model relies on that `CLAIMS.md` carried as measured or "not in Lean".

* §1 ★ **The sampler bridge.** A `*`-subalgebra of matrices is closed (a finite-dimensional subspace), so it is closed
  under `exp` (Mathlib's `NormedSpace.exp_mem`); `exp X` is unitary when `X` is anti-Hermitian. `exp_gauge_unitary`:
  for anti-Hermitian `X` in the real carrier, `u = exp X` is a unitary of the carrier, so `real_gauge_covariance` applies
  to the unitaries the model samples; `exp_gauge_unitary_complex` is the same for the complex carrier, where the tests
  sample.
* §2 ★★ **The record's gauge coordinates** (`record_real.py`). `vacNab_eq_physMap`: for real antisymmetric `L`,
  `ad(L) ⊗ 1 = ψ(L·1) + Jψ(L·1)J⁻¹`, so the real antisymmetric part of `Tr_{H_F} A` is a shift of `L` (`tau_scal`:
  `τ(L·1) = 32 L`). `recNab_injective` and `recNab_surjective`: `(L, M) ↦ ad(L) ⊗ 1 + ψ(M) + Jψ(M)J⁻¹`, with `L` real
  antisymmetric and `M` skew with `Re τ(M) = 0` (`recCut`), is injective and reaches every `∇` the unrestricted pair
  `(L, M)` reaches. So the record's tuple is a coordinate system for `∇`, not an over-parametrisation.
* §3 ★ **Constant modes.** `specAction_kr1`: fields `1_K ⊗ x` have `K`-fold spectral action. `constNab_eq`,
  `constPhi_eq`: at `L = 0`, `A_μ = ψ(1_N ⊗ a_μ)`, `H = H(1_N ⊗ q)`, the fluctuated fields are `1_{N²} ⊗` one-site
  fields. `constMode_action`: `S_N = N² · S_site`, and `constMode_action_scaling`: `S_N = N² · S_1`, the reduction
  prereg §12.1 used.
-/

open Matrix Compatibility.NCG NormedSpace
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  ★ The sampler bridge: `exp X` stays in the carrier -/

section Exp
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ℝ` acts continuously on `ℂ`. Instance search does not find this at the pin: `NormedSpace ℝ ℂ` resolves through
`NormedSpace.complexToReal`, whose scalar action does not match `ℂ`'s own at reducible transparency. -/
theorem continuousSMul_real_complex : ContinuousSMul ℝ ℂ :=
  ⟨by simpa only [Complex.real_smul] using (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd⟩

/-- A `*`-subalgebra of matrices is closed: it is a finite-dimensional subspace. -/
theorem starSub_isClosed (S : StarSubalgebra ℝ (Matrix ι ι ℂ)) : IsClosed (S : Set (Matrix ι ι ℂ)) :=
  haveI := continuousSMul_real_complex
  haveI : ContinuousSMul ℝ (Matrix ι ι ℂ) := inferInstanceAs (ContinuousSMul ℝ (ι → ι → ℂ))
  Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule S.toSubalgebra)

theorem exp_mem_starSub (S : StarSubalgebra ℝ (Matrix ι ι ℂ)) {X : Matrix ι ι ℂ} (hX : X ∈ S) : exp X ∈ S :=
  exp_mem (R := ℝ) (starSub_isClosed S) hX

/-- `exp X` is unitary when `X` is anti-Hermitian. -/
theorem exp_unitary_of_skew {X : Matrix ι ι ℂ} (hX : Xᴴ = -X) : exp X * (exp X)ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose, hX, ← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
    exp_zero]

end Exp

/-- ★ **The sampler bridge.** For anti-Hermitian `X` in the real carrier, `u = exp X` lies in the carrier and is unitary:
the hypotheses of `real_gauge_covariance`. -/
theorem exp_gauge_unitary {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hX : X ∈ realAlg N)
    (hXs : Xᴴ = -X) : exp X ∈ realAlg N ∧ exp X * (exp X)ᴴ = 1 :=
  ⟨exp_mem_starSub (realAlgStar N) hX, exp_unitary_of_skew hXs⟩

/-- ★ The same for the complex carrier `L(M_N(ℂ)) ⊗ π_F(A_F)`, where the tests sample `u = matrix_exp(A)`
(`test_gauge_covariance_of_the_carrier`, `test_product_action_gauge_invariant_order_one_and_witness`). -/
theorem exp_gauge_unitary_complex {X : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hX : X ∈ fiberAlg N) (hXs : Xᴴ = -X) : exp X ∈ fiberAlg N ∧ exp X * (exp X)ᴴ = 1 :=
  ⟨exp_mem_starSub (fiberAlgStar N) hX, exp_unitary_of_skew hXs⟩

/-! ## §2  ★★ The record's gauge coordinates -/

/-- `L·1_{A_F}` for a real matrix `L`. -/
noncomputable def scal (m : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) AFinite := fun i j => m i j • (1 : AFinite)

theorem scal_add (m n : Matrix (Fin N) (Fin N) ℝ) : scal (m + n) = scal m + scal n := by
  ext i j : 1
  show (m + n) i j • (1 : AFinite) = m i j • 1 + n i j • 1
  rw [Matrix.add_apply]; exact add_smul (m i j) (n i j) (1 : AFinite)

theorem scal_sub (m n : Matrix (Fin N) (Fin N) ℝ) : scal (m - n) = scal m - scal n := by
  ext i j : 1
  show (m - n) i j • (1 : AFinite) = m i j • 1 - n i j • 1
  rw [Matrix.sub_apply]; exact sub_smul (m i j) (n i j) (1 : AFinite)

theorem scal_skew {m : Matrix (Fin N) (Fin N) ℝ} (hm : mᵀ = -m) : scal m ∈ skewSub (Matrix (Fin N) (Fin N) AFinite) := by
  rw [mem_skewSub]
  ext i j : 1
  have h := congrFun (congrFun hm j) i
  simp only [transpose_apply, Matrix.neg_apply] at h
  simp [scal, Matrix.star_apply, h]
  rw [neg_smul (m j i) (1 : AFinite), neg_neg]

theorem scal_zero : scal (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext i j : 1
  show (0 : Matrix (Fin N) (Fin N) ℝ) i j • (1 : AFinite) = 0
  rw [Matrix.zero_apply]; exact zero_smul ℝ (1 : AFinite)

theorem conjM_rc (m : Matrix (Fin N) (Fin N) ℝ) : conjM (rc m) = rc m := by
  ext i j; simp [rc]

theorem psi_scal (m : Matrix (Fin N) (Fin N) ℝ) :
    psi N (scal m) = (rc m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
  show psi N (fun i j => m i j • (1 : AFinite)) = _
  rw [← pM_rc_eq_psi, pM, piF_one]

theorem jF_psi_scal (m : Matrix (Fin N) (Fin N) ℝ) :
    (fiberMF N).jF (psi N (scal m)) = ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ rc m) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ) := by
  rw [psi_scal]
  show (Tm N ⊗ₖ UF) * conjM ((rc m ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ)) *
    (Tm N ⊗ₖ UF)ᴴ = _
  rw [conjM_kronecker, conjM_kronecker, conjM_one, conjM_one, conjM_rc, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Tm_kron, Matrix.mul_assoc, Tm_conjTranspose, Tm_mul_self, Matrix.mul_one, Matrix.mul_one,
    UF_conjTranspose, UF_mul_self]

/-- ★ **`ad(L) ⊗ 1 = ψ(L·1) + Jψ(L·1)J⁻¹`** for real antisymmetric `L`: the base Dirac field is itself a physical gauge
field of the real carrier. -/
theorem vacNab_eq_physMap (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (hLr : ∀ μ, (Lr μ)ᵀ = -Lr μ) (μ : Fin 4) :
    vacNab (realL Lr) μ = physMap N (psi N (scal (Lr μ))) := by
  have hT : (rc (Lr μ))ᵀ = -rc (Lr μ) := by
    rw [show (rc (Lr μ))ᵀ = rc (Lr μ)ᵀ by ext i j; simp [rc], hLr]; ext i j; simp [rc]
  show adL (rc (Lr μ)) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ) =
    psi N (scal (Lr μ)) + (fiberMF N).jF (psi N (scal (Lr μ)))
  rw [jF_psi_scal, psi_scal, ← add_kronecker, adL, hT, kron_neg_right, sub_neg_eq_add]

theorem traceT_one : traceT (1 : AFinite) = 32 := by
  show trace (piF 1) = 32
  rw [piF_one, trace_one, Fintype.card_fin]; norm_num

/-- `τ(L·1) = 32 L`. -/
theorem tau_scal (m : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) : tau N (scal m) i j = 32 * (m i j : ℂ) := by
  show traceT (m i j • (1 : AFinite)) = _
  rw [map_smul, traceT_one, Complex.real_smul, mul_comm]

/-- For skew `M`, `τ(M)` is anti-Hermitian: its real part is antisymmetric. -/
theorem tau_re_antisymm {M : Matrix (Fin N) (Fin N) AFinite} (hM : M ∈ skewSub (Matrix (Fin N) (Fin N) AFinite))
    (i j : Fin N) : (tau N M j i).re = -(tau N M i j).re := by
  rw [mem_skewSub] at hM
  have h := congrFun (congrFun hM i) j
  simp only [Matrix.star_apply, Matrix.neg_apply] at h
  have e : tau N M i j = -star (tau N M j i) := by
    show traceT (M i j) = -star (traceT (M j i))
    rw [← traceT_star, h, map_neg, neg_neg]
  rw [e, Complex.neg_re, Complex.star_def, Complex.conj_re, neg_neg]

/-- The record's gauge cut: `M` skew with `Re τ(M) = 0`. -/
def recCut (N : ℕ) : Set (Matrix (Fin N) (Fin N) AFinite) :=
  {M | M ∈ skewSub (Matrix (Fin N) (Fin N) AFinite) ∧ ∀ i j, (tau N M i j).re = 0}

/-- The record's gauge field `∇ = ad(L) ⊗ 1 + ψ(M) + Jψ(M)J⁻¹`. -/
noncomputable def recNab (L : Matrix (Fin N) (Fin N) ℝ) (M : Matrix (Fin N) (Fin N) AFinite) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  adL (rc L) ⊗ₖ (1 : Matrix (Fin 32) (Fin 32) ℂ) + physMap N (psi N M)

theorem recNab_eq {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L) (M : Matrix (Fin N) (Fin N) AFinite) :
    recNab L M = physMap N (psi N (scal L + M)) := by
  have := vacNab_eq_physMap (fun _ => L) (fun _ => hL) 0
  rw [recNab, map_add, map_add, ← this]; rfl

/-- ★★ **The record's coordinates are injective.** -/
theorem recNab_injective {L L' : Matrix (Fin N) (Fin N) ℝ} {M M' : Matrix (Fin N) (Fin N) AFinite} (hL : Lᵀ = -L)
    (hL' : L'ᵀ = -L') (hM : M ∈ recCut N) (hM' : M' ∈ recCut N) (h : recNab L M = recNab L' M') :
    L = L' ∧ M = M' := by
  have hD : (L - L')ᵀ = -(L - L') := by rw [transpose_sub, hL, hL', neg_sub_neg, neg_sub]
  set Z := scal (L - L') + (M - M') with hZ
  have hZs : Z ∈ skewSub (Matrix (Fin N) (Fin N) AFinite) :=
    Submodule.add_mem _ (scal_skew hD) (Submodule.sub_mem _ hM.1 hM'.1)
  have h0 : physMap N (psi N Z) = 0 := by
    rw [hZ, scal_sub, show scal L - scal L' + (M - M') = (scal L + M) - (scal L' + M') by abel, map_sub, map_sub,
      ← recNab_eq hL, ← recNab_eq hL', h, sub_self]
  have hz : Z = 0 := psi_injective (by
    rw [phys_injective ⟨⟨Z, rfl⟩, psi_mem_skew hZs⟩ h0, map_zero])
  have hLL : L = L' := by
    ext i j
    have := congrArg (fun W => (tau N W i j).re) hz
    simp only [hZ, map_add, map_sub, Matrix.add_apply, Matrix.sub_apply, Complex.add_re, Complex.sub_re, tau_scal,
      hM.2 i j, hM'.2 i j, map_zero, Matrix.zero_apply, Complex.zero_re] at this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at this
    norm_num at this
    linarith
  refine ⟨hLL, ?_⟩
  rw [hZ, hLL, sub_self, scal_zero, zero_add] at hz
  exact sub_eq_zero.mp hz

/-- ★★ **The record's coordinates reach every `∇`.** Any real antisymmetric `L` and skew `M` give the same `∇` as
`L + X` and `M − X·1`, with `X = Re τ(M) / 32`, and `M − X·1` lies in the record's cut. -/
theorem recNab_surjective {L : Matrix (Fin N) (Fin N) ℝ} {M : Matrix (Fin N) (Fin N) AFinite} (hL : Lᵀ = -L)
    (hM : M ∈ skewSub (Matrix (Fin N) (Fin N) AFinite)) :
    ∃ L' M', L'ᵀ = -L' ∧ M' ∈ recCut N ∧ recNab L' M' = recNab L M := by
  set X : Matrix (Fin N) (Fin N) ℝ := fun i j => (tau N M i j).re / 32 with hX
  have hXT : Xᵀ = -X := by
    ext i j; simp only [hX, transpose_apply, Matrix.neg_apply, tau_re_antisymm hM i j, neg_div]
  have hL' : (L + X)ᵀ = -(L + X) := by rw [transpose_add, hL, hXT, neg_add]
  refine ⟨L + X, M - scal X, hL', ⟨Submodule.sub_mem _ hM (scal_skew hXT), fun i j => ?_⟩, ?_⟩
  · rw [map_sub, Matrix.sub_apply, Complex.sub_re, tau_scal, Complex.mul_re]
    simp only [hX, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    norm_num; ring
  · rw [recNab_eq hL', recNab_eq hL, scal_add, show scal L + scal X + (M - scal X) = scal L + M by abel]

/-! ## §3  ★ Constant modes: `S_N = N² · S_1` -/

section Kr1
variable {K ι : Type*} [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem kr1_mul (A B : Matrix ι ι ℂ) : ((1 : Matrix K K ℂ) ⊗ₖ A) * (1 ⊗ₖ B) = 1 ⊗ₖ (A * B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem kr1_sub (A B : Matrix ι ι ℂ) : ((1 : Matrix K K ℂ) ⊗ₖ A) - (1 ⊗ₖ B) = 1 ⊗ₖ (A - B) :=
  (kron_sub_right _ _ _).symm

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem kr1_sum (f : Fin 4 → Matrix ι ι ℂ) : ∑ μ, (1 : Matrix K K ℂ) ⊗ₖ f μ = 1 ⊗ₖ ∑ μ, f μ := by
  simp [Fin.sum_univ_four, kronecker_add]

omit [DecidableEq ι] in
theorem trace_kr1 (A : Matrix ι ι ℂ) : trace ((1 : Matrix K K ℂ) ⊗ₖ A) = Fintype.card K * trace A := by
  rw [trace_kronecker, trace_one]

variable (n : Fin 4 → Matrix ι ι ℂ) (f : Matrix ι ι ℂ)

omit [DecidableEq ι] in
theorem lap_kr1 : lap (fun μ => (1 : Matrix K K ℂ) ⊗ₖ n μ) (1 ⊗ₖ f) = 1 ⊗ₖ lap n f := by
  simp only [lap, kr1_mul, kr1_sum, kr1_sub]

omit [DecidableEq ι] in
theorem curv_kr1 (μ ν : Fin 4) : curv (fun μ => (1 : Matrix K K ℂ) ⊗ₖ n μ) μ ν = 1 ⊗ₖ curv n μ ν := by
  simp only [curv, kr1_mul, kr1_sub]

omit [DecidableEq ι] in
theorem hkin_kr1 (μ : Fin 4) : hkin (fun μ => (1 : Matrix K K ℂ) ⊗ₖ n μ) (1 ⊗ₖ f) μ = 1 ⊗ₖ hkin n f μ := by
  simp only [hkin, kr1_mul, kr1_sub]

/-- ★ **Fields `1_K ⊗ x` have `K`-fold spectral action**, for any fields and any `g`. -/
theorem specAction_kr1 (g : ℂ) :
    specAction g (cliffD (fun μ => (1 : Matrix K K ℂ) ⊗ₖ n μ) (1 ⊗ₖ f)) =
      Fintype.card K * specAction g (cliffD n f) := by
  simp only [specAction, trace_four_sectors, trace_cliffD_sq, lap_kr1, curv_kr1, hkin_kr1, kr1_mul, trace_kr1, ymSum]
  simp only [← Finset.mul_sum]
  ring

end Kr1

theorem psi_diagonal_const (a : AFinite) :
    psi N (diagonal fun _ => a) = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ piF a := by
  ext ⟨⟨i, j⟩, f⟩ ⟨⟨k, l⟩, g⟩
  rw [psi_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases hjl : j = l
  · subst hjl
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, piF_zero']
  · simp [hjl]

theorem jF_kr1 (X : Matrix (Fin 32) (Fin 32) ℂ) :
    (fiberMF N).jF ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ X) = 1 ⊗ₖ (UF * conjM X * UFᴴ) := by
  show (Tm N ⊗ₖ UF) * conjM ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ X) * (Tm N ⊗ₖ UF)ᴴ = _
  rw [conjM_kronecker, conjM_one, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Tm_conjTranspose, Tm_mul_self]

theorem higgsPhi_diagonal_const (Y : Yukawa) (q : Quaternion ℝ) :
    higgsPhi N Y (diagonal fun _ => q) = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ omegaQ Y (star q, q) := by
  have hoff : ∀ a b : Fin N, a ≠ b →
      omegaQ Y (qdag (diagonal fun _ => q) a b, (diagonal fun _ => q) a b) = 0 := by
    intro a b hab
    have h1 : qdag (diagonal fun _ => q) a b = 0 := by
      show star ((diagonal fun _ => q) b a) = 0
      rw [diagonal_apply_ne _ (Ne.symm hab), star_zero]
    rw [h1, diagonal_apply_ne _ hab]
    exact map_zero (omegaQ Y)
  have hdiag : ∀ a : Fin N,
      omegaQ Y (qdag (diagonal fun _ => q) a a, (diagonal fun _ => q) a a) = omegaQ Y (star q, q) := by
    intro a
    show omegaQ Y (star ((diagonal fun _ => q) a a), (diagonal fun _ => q) a a) = _
    rw [diagonal_apply_eq]
  ext ⟨⟨i, j⟩, f⟩ ⟨⟨k, l⟩, g⟩
  show (∑ a, ∑ b, (single a b (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ
    omegaQ Y (qdag (diagonal fun _ => q) a b, (diagonal fun _ => q) a b)) ((i, j), f) ((k, l), g) = _
  rw [Matrix.sum_apply, Finset.sum_eq_single i, Matrix.sum_apply, Finset.sum_eq_single k]
  · rw [kroneckerMap_apply, kroneckerMap_apply, kroneckerMap_apply]
    by_cases hik : i = k
    · subst hik; rw [hdiag]; simp [Matrix.one_apply]
    · rw [hoff i k hik]; simp [Matrix.one_apply, hik]
  all_goals first
    | (intro b _ hb; simp [Matrix.sum_apply, kroneckerMap_apply, hb])
    | simp

/-- The one-site gauge field `π_F(a) + J_F π_F(a) J_F⁻¹`. -/
noncomputable def siteNab (a : Fin 4 → AFinite) : Fin 4 → Matrix (Fin 32) (Fin 32) ℂ :=
  fun μ => piF (a μ) + UF * conjM (piF (a μ)) * UFᴴ

/-- The one-site Higgs field `D_F + ω + J_F ω J_F⁻¹`, `ω = Ω(q*, q)`. -/
noncomputable def sitePhi (Y : Yukawa) (q : Quaternion ℝ) (D : HFGen →ₗ[ℝ] HFGen) : Matrix (Fin 32) (Fin 32) ℂ :=
  fmat D + omegaQ Y (star q, q) + UF * conjM (omegaQ Y (star q, q)) * UFᴴ

/-- The model's fluctuated gauge field at a constant mode: `L = 0`, `A_μ = ψ(1_N ⊗ a_μ)`. -/
noncomputable def constNab (N : ℕ) (a : Fin 4 → AFinite) :
    Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  fun μ => vacNab (realL (0 : Fin 4 → Matrix (Fin N) (Fin N) ℝ)) μ + psi N (diagonal fun _ => a μ) +
    (fiberMF N).jF (psi N (diagonal fun _ => a μ))

/-- The model's fluctuated Higgs field at a constant mode: `H = H(1_N ⊗ q)`. -/
noncomputable def constPhi (N : ℕ) (Y : Yukawa) (q : Quaternion ℝ) (D : HFGen →ₗ[ℝ] HFGen) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ :=
  vacPhi N D + higgsPhi N Y (diagonal fun _ => q) + (fiberMF N).jF (higgsPhi N Y (diagonal fun _ => q))

theorem constNab_eq (a : Fin 4 → AFinite) :
    constNab N a = fun μ => (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ siteNab a μ := by
  funext μ
  have h0 : vacNab (realL (0 : Fin 4 → Matrix (Fin N) (Fin N) ℝ)) μ = 0 := by
    ext ⟨⟨i, j⟩, f⟩ ⟨⟨k, l⟩, g⟩; simp [vacNab, adL, realL, rc, kroneckerMap_apply]
  rw [constNab, h0, zero_add, psi_diagonal_const, jF_kr1, ← kronecker_add, siteNab]

theorem constPhi_eq (Y : Yukawa) (q : Quaternion ℝ) (D : HFGen →ₗ[ℝ] HFGen) :
    constPhi N Y q D = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ sitePhi Y q D := by
  rw [constPhi, vacPhi, higgsPhi_diagonal_const, jF_kr1, ← kronecker_add, ← kronecker_add, sitePhi]

/-- ★ **Constant modes: `S_N = N² · S_site`.** -/
theorem constMode_action (g : ℂ) (a : Fin 4 → AFinite) (Y : Yukawa) (q : Quaternion ℝ) (D : HFGen →ₗ[ℝ] HFGen) :
    specAction g (cliffD (constNab N a) (constPhi N Y q D)) =
      (N * N : ℂ) * specAction g (cliffD (siteNab a) (sitePhi Y q D)) := by
  rw [constNab_eq, constPhi_eq, specAction_kr1, Fintype.card_prod, Fintype.card_fin]; push_cast; ring

/-- ★ **`S_N = N² · S_1`** at every constant mode: the reduction of prereg §12.1. -/
theorem constMode_action_scaling (g : ℂ) (a : Fin 4 → AFinite) (Y : Yukawa) (q : Quaternion ℝ)
    (D : HFGen →ₗ[ℝ] HFGen) :
    specAction g (cliffD (constNab N a) (constPhi N Y q D)) =
      (N * N : ℂ) * specAction g (cliffD (constNab 1 a) (constPhi 1 Y q D)) := by
  rw [constMode_action, constMode_action (N := 1)]; push_cast; ring

end CCM.Fuzzy
