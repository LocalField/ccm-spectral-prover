import CCM.Fuzzy.RealForm

/-!
# Gauge and Higgs covariance of the real form (link 5)

The complex model's `vac_gauge_covariance` and `vac_higgs_covariance` only say that the transformed fields stay in
the **complex** carrier. The real form needs its own statements. Both come from the generic theorems
`gauge_covariance_sub` and `higgs_covariance_sub` (`Gauge.lean`), at `S = realAlgStar`:

* `realAlgStar N`: the real carrier `M_N(ℝ) ⊗ π_F(A_F)` as a `*`-subalgebra of the complex one.
* `realAlg_comm_nab`: real antisymmetric `L` gives real commutators, `[ad(L_μ) ⊗ 1, L(n) ⊗ π_F(b)] = L([L_μ, n]) ⊗ π_F(b)`
  with `[L_μ, n]` real.
* `real_gauge_covariance`: for a unitary `u` of the real carrier, `A′ = uAu* + u[∇⁰_μ, u*]` stays in the real carrier.
* `higgsReal N D`, the real Higgs carrier `span_ℝ {x[Φ⁰, y] : x, y ∈ M_N(ℝ) ⊗ π_F(A_F)}`; `real_higgs_covariance`:
  `H′` stays in it.
* `real_DA_gauge_covariance`: both at once, on the whole fluctuated `D_A`.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

theorem pM_rc_mul (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) :
    pM (rc m) a * pM (rc n) b = pM (rc (m * n)) (a * b) := by
  simp only [pM, ← mul_kronecker_mul, Matrix.mul_one, piF_mul, rc_mul]

theorem realAlg_mul {x y : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ realAlg N)
    (hy : y ∈ realAlg N) : x * y ∈ realAlg N := by
  rw [realAlg_eq_span] at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨⟨m, a⟩, rfl⟩ := hx'; obtain ⟨⟨n, b⟩, rfl⟩ := hy'
      show pM (rc m) a * pM (rc n) b ∈ _
      rw [pM_rc_mul]; exact Submodule.subset_span ⟨(m * n, a * b), rfl⟩
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ r hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r hx

theorem realAlg_one : (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) ∈ realAlg N := by
  have h : rc (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by ext i j; simp [rc, Matrix.one_apply]; split_ifs <;> simp
  rw [← pM_one_one, ← h]; exact pM_rc_mem _ _

theorem realAlg_conjTranspose {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hx : x ∈ realAlg N) : xᴴ ∈ realAlg N := by
  rw [realAlg_eq_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx'
    show (pM (rc m) a)ᴴ ∈ _
    rw [pM_conjTranspose, rc_conjTranspose]; exact Submodule.subset_span ⟨(mᵀ, star a), rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : (r • x)ᴴ = r • xᴴ := by ext; simp [conjTranspose_apply]
    rw [e]; exact Submodule.smul_mem _ r hx

/-- The real carrier lies in the complex one. -/
theorem realAlg_le {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ realAlg N) :
    x ∈ fiberAlg N := by
  rw [realAlg_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx' => obtain ⟨⟨m, a⟩, rfl⟩ := hx'; exact pM_mem _ _
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_of_tower_mem _ r hx

/-- ★ **The real carrier `M_N(ℝ) ⊗ π_F(A_F)` as a `*`-subalgebra.** -/
noncomputable def realAlgStar (N : ℕ) :
    StarSubalgebra ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) where
  carrier := realAlg N
  mul_mem' := realAlg_mul
  one_mem' := realAlg_one
  add_mem' := (realAlg N).add_mem
  zero_mem' := (realAlg N).zero_mem
  algebraMap_mem' r := by rw [Algebra.algebraMap_eq_smul_one]; exact (realAlg N).smul_mem r realAlg_one
  star_mem' hx := by rw [star_eq_conjTranspose]; exact realAlg_conjTranspose hx

/-- ★ **Real `L` gives real commutators**: `[ad(L_μ) ⊗ 1, L(n) ⊗ π_F(b)] = L([L_μ, n]) ⊗ π_F(b)` with `[L_μ, n]` real. -/
theorem vacNab_comm_rc (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (μ : Fin 4) (n : Matrix (Fin N) (Fin N) ℝ)
    (b : AFinite) :
    vacNab (realL Lr) μ * pM (rc n) b - pM (rc n) b * vacNab (realL Lr) μ = pM (rc (Lr μ * n - n * Lr μ)) b := by
  rw [vacNab_comm, rc_sub, rc_mul, rc_mul]; rfl

theorem realAlg_comm_nab (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (μ : Fin 4)
    {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ realAlg N) :
    vacNab (realL Lr) μ * x - x * vacNab (realL Lr) μ ∈ realAlg N := by
  rw [realAlg_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨⟨n, b⟩, rfl⟩ := hx'
    show vacNab (realL Lr) μ * pM (rc n) b - pM (rc n) b * vacNab (realL Lr) μ ∈ _
    rw [vacNab_comm_rc]; exact pM_rc_mem _ _
  | zero => simp [Submodule.zero_mem]
  | add x y _ _ hx hy =>
    have e : vacNab (realL Lr) μ * (x + y) - (x + y) * vacNab (realL Lr) μ =
        (vacNab (realL Lr) μ * x - x * vacNab (realL Lr) μ) + (vacNab (realL Lr) μ * y - y * vacNab (realL Lr) μ) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : vacNab (realL Lr) μ * (r • x) - (r • x) * vacNab (realL Lr) μ =
        r • (vacNab (realL Lr) μ * x - x * vacNab (realL Lr) μ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e]; exact Submodule.smul_mem _ r hx

section Real
variable (Lr : Fin 4 → Matrix (Fin N) (Fin N) ℝ) (hLr : ∀ μ, (Lr μ)ᵀ = -Lr μ)

include hLr in
/-- ★★ **Gauge covariance of the real form.** For a unitary `u` of the real carrier and `A` in it,
`A′ = uAu* + u[∇⁰_μ, u*]` is again in the **real** carrier, anti-Hermitian when `A` is. -/
theorem real_gauge_covariance (μ : Fin 4) {u A : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hu : u ∈ realAlg N) (hU : u * uᴴ = 1) (hA : A ∈ realAlg N) :
    let A' := u * A * uᴴ + u * (vacNab (realL Lr) μ * uᴴ - uᴴ * vacNab (realL Lr) μ)
    u * (fiberMF N).jF u * (vacNab (realL Lr) μ + A + (fiberMF N).jF A) * (u * (fiberMF N).jF u)ᴴ =
        vacNab (realL Lr) μ + A' + (fiberMF N).jF A' ∧ A' ∈ realAlg N ∧ (Aᴴ = -A → A'ᴴ = -A') :=
  gauge_covariance_sub (realAlgStar N) (fun _ hx => realAlg_le hx) (realL Lr) (realL_anti hLr) μ
    (fun _ hx => realAlg_comm_nab Lr μ hx) hu hU hA

/-- The real Higgs carrier `span_ℝ {x[Φ⁰, y] : x, y ∈ M_N(ℝ) ⊗ π_F(A_F)}`. -/
noncomputable def higgsReal (N : ℕ) (D : HFGen →ₗ[ℝ] HFGen) := higgsSpan (realAlgStar N) D

/-- ★★ **Higgs covariance of the real form.** `H′ = uHu* + u[Φ⁰, u*]` stays in the real Higgs carrier. -/
theorem real_higgs_covariance {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D)
    {u H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hu : u ∈ realAlg N) (hU : u * uᴴ = 1)
    (hH : H ∈ higgsReal N D) :
    let H' := u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
    u * (fiberMF N).jF u * (vacPhi N D + H + (fiberMF N).jF H) * (u * (fiberMF N).jF u)ᴴ =
        vacPhi N D + H' + (fiberMF N).jF H' ∧ H' ∈ higgsReal N D ∧ (Hᴴ = H → H'ᴴ = H') :=
  higgs_covariance_sub h (realAlgStar N) (fun _ hx => realAlg_le hx) hu hU hH

include hLr in
/-- ★★★ **Gauge covariance of the whole real-form `D_A`.** -/
theorem real_DA_gauge_covariance {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D)
    {u : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hu : u ∈ realAlg N) (hU : u * uᴴ = 1)
    (A : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (hA : ∀ μ, A μ ∈ realAlg N)
    {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsReal N D) :
    let W := u * (fiberMF N).jF u
    let A' := fun μ => u * A μ * uᴴ + u * (vacNab (realL Lr) μ * uᴴ - uᴴ * vacNab (realL Lr) μ)
    let H' := u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) *
        cliffD (fun μ => vacNab (realL Lr) μ + A μ + (fiberMF N).jF (A μ)) (vacPhi N D + H + (fiberMF N).jF H) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ =
      cliffD (fun μ => vacNab (realL Lr) μ + A' μ + (fiberMF N).jF (A' μ)) (vacPhi N D + H' + (fiberMF N).jF H') ∧
      (∀ μ, A' μ ∈ realAlg N) ∧ H' ∈ higgsReal N D := by
  intro W A' H'
  refine ⟨?_, fun μ => (real_gauge_covariance Lr hLr μ hu hU (hA μ)).2.1, (real_higgs_covariance h hu hU hH).2.1⟩
  rw [← cliffD_conj]
  congr 1
  · funext μ; exact (real_gauge_covariance Lr hLr μ hu hU (hA μ)).1
  · exact (real_higgs_covariance h hu hU hH).1

end Real

end CCM.Fuzzy
