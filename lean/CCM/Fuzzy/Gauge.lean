import CCM.Fuzzy.Fluct

/-!
# Gauge covariance of the fuzzy `(0,4) × F` model (link 5, `§11 P4`)

A gauge transformation is `U = u · JuJ⁻¹` with `u` unitary in the algebra. `fuzzy.py` checks numerically that it maps
`∇_μ = ad(L_μ) + A_μ + J A_μ J⁻¹` to a field of the same form, with `A_μ` staying in the carrier, and that the
Yang–Mills term is invariant.

* `gauge_covariance` (generic): for `δ` with `JδJ⁻¹ = δ` that satisfies order one against `u`, and `A` that
  commutes with the opposite algebra,
  `U (δ + A + JAJ⁻¹) U* = δ + A′ + JA′J⁻¹` with `A′ = uAu* + u[δ, u*]`.
* `vac_gauge_covariance`: the model instance. The fiber algebra is `fiberAlg N = span {L(m) ⊗ π_F(a)}`, the gauge
  carrier, a `*`-algebra (`fiberAlg_star`, from `piF_star`). For any unitary `u ∈ fiberAlg` and `A ∈ fiberAlg`, the
  transformed field again has `A′ ∈ fiberAlg`, anti-Hermitian when `A` is. `exp X ∈ fiberAlg` is **not** proved:
  `fuzzy.py`'s sampling `u = exp(X)` is a numerical bridge to this theorem.
* `vac_higgs_covariance`: the same for the Higgs, with carrier `higgsAlg N D = span {x[Φ⁰, y] : x, y ∈ fiberAlg}`.
* `vac_DA_gauge_covariance`: both at once, on the whole Clifford-form `D_A`.
* `ym_gauge_invariant`: the Yang–Mills term is invariant under any unitary conjugation of the `∇_μ`, and
  `trace_four_conj`, `trace_two_conj` do the same for the whole action `Tr D⁴ + g Tr D²`.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

section Generic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi: order one in one order plus order zero gives order one in the other order. -/
theorem jacobi_commute {δ a b : Matrix ι ι ℂ} (h1 : Commute (δ * a - a * δ) b) (h0 : Commute a b) :
    Commute (δ * b - b * δ) a := by
  have e := h1.eq
  show (δ * b - b * δ) * a = a * (δ * b - b * δ)
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at e ⊢
  rw [h0.eq] at e
  have hb : b * (a * δ) = a * (b * δ) := by rw [← Matrix.mul_assoc, ← h0.eq, Matrix.mul_assoc]
  rw [hb, sub_eq_iff_eq_add] at e
  rw [e]; abel

namespace RealEvenData
variable (X : RealEvenData ι)
theorem jc_one : X.jc 1 = 1 := by rw [jc, conjM_one, Matrix.mul_one, X.U_unit']
theorem jc_sub (A B : Matrix ι ι ℂ) : X.jc (A - B) = X.jc A - X.jc B := by
  simp only [jc, conjM_sub, Matrix.mul_sub, Matrix.sub_mul]
theorem jc_zero : X.jc 0 = 0 := by simp [jc, conjM_zero]
theorem jc_smul (c : ℂ) (A : Matrix ι ι ℂ) : X.jc (c • A) = star c • X.jc A := by
  simp only [jc, conjM_smul, Matrix.smul_mul, Matrix.mul_smul]
end RealEvenData

/-- ★ **Gauge covariance.** `U = u · JuJ⁻¹` maps `δ + A + JAJ⁻¹` to `δ + A′ + JA′J⁻¹`, `A′ = uAu* + u[δ, u*]`. -/
theorem gauge_covariance (X : RealEvenData ι) {δ u A : Matrix ι ι ℂ} (hU : u * uᴴ = 1) (hδJ : X.jc δ = δ)
    (huv : Commute u (X.jc u)) (huvh : Commute u (X.jc uᴴ)) (hδ1 : Commute (δ * u - u * δ) (X.jc uᴴ))
    (hAv : Commute A (X.jc u)) (huA : Commute u (X.jc A)) :
    u * X.jc u * (δ + A + X.jc A) * (u * X.jc u)ᴴ =
      δ + (u * A * uᴴ + u * (δ * uᴴ - uᴴ * δ)) + X.jc (u * A * uᴴ + u * (δ * uᴴ - uᴴ * δ)) := by
  have hvh : X.jc uᴴ = (X.jc u)ᴴ := X.jc_conjTranspose u
  have hvv : X.jc u * (X.jc u)ᴴ = 1 := by rw [← hvh, ← X.jc_mul, hU, X.jc_one]
  set c := u * (δ * uᴴ - uᴴ * δ) with hc
  have e1 : u * δ * uᴴ = δ + c := by
    rw [hc, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]; abel
  have p1 : X.jc u * δ * (X.jc u)ᴴ = δ + X.jc c := by
    calc X.jc u * δ * (X.jc u)ᴴ = X.jc u * X.jc δ * X.jc uᴴ := by rw [hδJ, hvh]
      _ = δ + X.jc c := by rw [← X.jc_mul, ← X.jc_mul, e1, X.jc_add, hδJ]
  have hcJ : X.jc c = X.jc u * (δ * X.jc uᴴ - X.jc uᴴ * δ) := by
    rw [hc, X.jc_mul, X.jc_sub, X.jc_mul, X.jc_mul, hδJ]
  have e3 : Commute u (X.jc c) := by
    rw [hcJ]; exact huv.mul_right (jacobi_commute hδ1 huvh).symm
  have p2 : X.jc u * A * (X.jc u)ᴴ = A := by rw [← hAv.eq, Matrix.mul_assoc, hvv, Matrix.mul_one]
  have p3 : X.jc u * X.jc A * (X.jc u)ᴴ = X.jc (u * A * uᴴ) := by rw [X.jc_mul, X.jc_mul, hvh]
  have q3 : u * X.jc (u * A * uᴴ) * uᴴ = X.jc (u * A * uᴴ) := by
    have h3 : Commute u (X.jc (u * A * uᴴ)) := by
      rw [← p3]; exact (huv.mul_right huA).mul_right (by rw [← hvh]; exact huvh)
    rw [h3.eq, Matrix.mul_assoc, hU, Matrix.mul_one]
  have q1 : u * (δ + X.jc c) * uᴴ = δ + c + X.jc c := by
    rw [Matrix.mul_add, Matrix.add_mul, e1, e3.eq, Matrix.mul_assoc (X.jc c), hU, Matrix.mul_one]
  calc u * X.jc u * (δ + A + X.jc A) * (u * X.jc u)ᴴ
      = u * (X.jc u * δ * (X.jc u)ᴴ) * uᴴ + u * (X.jc u * A * (X.jc u)ᴴ) * uᴴ +
          u * (X.jc u * X.jc A * (X.jc u)ᴴ) * uᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = δ + (u * A * uᴴ + c) + X.jc (u * A * uᴴ + c) := by
        rw [p1, p2, p3, q1, q3, X.jc_add]; abel

/-- The gauge transformation is unitary. -/
theorem gauge_unitary (X : RealEvenData ι) {u : Matrix ι ι ℂ} (hU : u * uᴴ = 1) :
    u * X.jc u * (u * X.jc u)ᴴ = 1 := by
  have hvv : X.jc u * (X.jc u)ᴴ = 1 := by rw [← X.jc_conjTranspose, ← X.jc_mul, hU, X.jc_one]
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X.jc u), hvv, Matrix.one_mul, hU]

theorem nsq_conj {W X : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) : nsq (W * X * Wᴴ) = nsq X := by
  have c : ∀ Z : Matrix ι ι ℂ, Wᴴ * (W * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  rw [nsq, nsq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc, c]
  rw [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hW, Matrix.mul_one]

end Generic

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem curv_conj {W : Matrix κ κ ℂ} (hW : Wᴴ * W = 1) (nab : Fin 4 → Matrix κ κ ℂ) (μ ν : Fin 4) :
    curv (fun μ => W * nab μ * Wᴴ) μ ν = W * curv nab μ ν * Wᴴ := by
  have c : ∀ Z : Matrix κ κ ℂ, Wᴴ * (W * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  simp only [curv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, c]

/-- ★ **The Yang–Mills term is gauge invariant** (any unitary conjugation of the `∇_μ`). -/
theorem ym_gauge_invariant {W : Matrix κ κ ℂ} (hW : Wᴴ * W = 1) (nab : Fin 4 → Matrix κ κ ℂ) :
    ymSum (fun μ ν => nsq (curv (fun μ => W * nab μ * Wᴴ) μ ν)) = ymSum (fun μ ν => nsq (curv nab μ ν)) := by
  simp only [curv_conj hW, nsq_conj hW]

/-- Fiberwise conjugation is conjugation by `1 ⊗ W`. -/
theorem cliffD_conj (W : Matrix κ κ ℂ) (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) :
    cliffD (fun μ => W * nab μ * Wᴴ) (W * Φ * Wᴴ) =
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) * cliffD nab Φ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ := by
  simp only [cliffD, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum,
    Finset.sum_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The whole action `Tr D⁴` is invariant under a fiberwise unitary. -/
theorem trace_four_conj {W : Matrix κ κ ℂ} (hW : Wᴴ * W = 1) (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) :
    let D' := cliffD (fun μ => W * nab μ * Wᴴ) (W * Φ * Wᴴ)
    trace (D' * D' * (D' * D')) = trace (cliffD nab Φ * cliffD nab Φ * (cliffD nab Φ * cliffD nab Φ)) := by
  intro D'
  have hV : ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  have c : ∀ Z, ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ * (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) * Z) = Z :=
    fun Z => by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  simp only [D', cliffD_conj, Matrix.mul_assoc, c]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

/-- The `g Tr D²` term of the action is invariant under a fiberwise unitary too. -/
theorem trace_two_conj {W : Matrix κ κ ℂ} (hW : Wᴴ * W = 1) (nab : Fin 4 → Matrix κ κ ℂ) (Φ : Matrix κ κ ℂ) :
    let D' := cliffD (fun μ => W * nab μ * Wᴴ) (W * Φ * Wᴴ)
    trace (D' * D') = trace (cliffD nab Φ * cliffD nab Φ) := by
  intro D'
  have hV : ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, hW, one_kronecker_one]
  have c : ∀ Z, ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ * (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) * Z) = Z :=
    fun Z => by rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
  simp only [D', cliffD_conj, Matrix.mul_assoc, c]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

/-! ## The model instance -/

variable {N : ℕ}

/-- The gauge carrier `span {L(m) ⊗ π_F(a)}` on the fiber. -/
noncomputable def fiberAlg (N : ℕ) : Submodule ℂ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  Submodule.span ℂ (Set.range fun p : Matrix (Fin N) (Fin N) ℂ × AFinite => pM p.1 p.2)

theorem pM_mem (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) : pM m a ∈ fiberAlg N :=
  Submodule.subset_span ⟨(m, a), rfl⟩

theorem frobPair_mulL (M x y : HFBlock) : frobPair (M * x) y = frobPair x (Mᴴ * y) := by
  simp only [frobPair, conjTranspose_mul, Matrix.mul_assoc]

theorem frobPairGen_conj_symm (x y : HFGen) : frobPairGen x y = star (frobPairGen y x) := by
  simp only [frobPairGen, star_add, ← frobPair_conj_symm]

/-- `π_F(a*)` is the Frobenius adjoint of `π_F(a)` (from `piWeak_star`, `piColour_star`). -/
theorem bimodLCCM_adjoint (a : AFinite) (x y : HFGen) :
    frobPairGen (bimodLCCM a x) y = frobPairGen x (bimodLCCM (star a) y) := by
  simp only [frobPairGen, bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, piWeak_star, piColour_star,
    frobPair_mulL]

theorem dc_bimodL_star (a : AFinite) (u v : Fin 32) :
    dc (bimodLCCM (star a)) u v = star (dc (bimodLCCM a) v u) := by
  show ccoef v (bimodLCCM (star a) (cu u)) = star (ccoef u (bimodLCCM a (cu v)))
  rw [← frobPairGen_cu_left, ← frobPairGen_cu_left, ← bimodLCCM_adjoint, frobPairGen_conj_symm]

/-- ★ **`π_F(a*) = π_F(a)*`** as complex matrices. -/
theorem piF_star (a : AFinite) : piF (star a) = (piF a)ᴴ := by
  ext v u
  simp only [piF, fmat, conjTranspose_apply]
  exact dc_bimodL_star a u v

theorem pM_conjTranspose (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) : (pM m a)ᴴ = pM mᴴ (star a) := by
  rw [pM, pM, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, piF_star]

/-- ★ **The carrier is closed under `*`.** -/
theorem fiberAlg_star {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ fiberAlg N) :
    xᴴ ∈ fiberAlg N := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx'
    show (pM m a)ᴴ ∈ fiberAlg N
    rw [pM_conjTranspose]; exact pM_mem _ _
  | zero => simp
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

/-- `J_F π(n, b) J_F⁻¹ = π°(n*, b*)` on the fiber. -/
theorem fiber_jF_pM (n : Matrix (Fin N) (Fin N) ℂ) (b : AFinite) : (fiberMF N).jF (pM n b) = pMo nᴴ (star b) := by
  have hn : conjM nᴴᴴ = nᴴᵀ := by ext i j; simp [conjTranspose_apply]
  apply (fiberMF N).toData.jc_eq_of
  show (Tm N ⊗ₖ UF) * conjM (pM n b) = pMo nᴴ (star b) * (Tm N ⊗ₖ UF)
  have e := fmat_J_opposite (star b)
  rw [star_star] at e
  conv_lhs => rw [show n = nᴴᴴ from (conjTranspose_conjTranspose n).symm]
  rw [pM, pMo, conjM_kronecker, conjM_kronecker, conjM_one, hn]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [Tm_kron, e]

/-- A bilinear property of generators extends to the span (conjugate-linear in the second slot through `jF`). -/
theorem span_commute {s : Set (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)}
    (Q : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →ₗ[ℂ]
      Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (h : ∀ a ∈ s, ∀ b ∈ s, Commute (Q a) ((fiberMF N).jF b)) :
    ∀ a ∈ Submodule.span ℂ s, ∀ b ∈ Submodule.span ℂ s, Commute (Q a) ((fiberMF N).jF b) := by
  intro a ha b hb
  induction hb using Submodule.span_induction with
  | mem b hb' =>
    induction ha using Submodule.span_induction with
    | mem a ha' => exact h a ha' b hb'
    | zero => rw [map_zero]; exact Commute.zero_left _
    | add x y _ _ hx hy => rw [map_add]; exact hx.add_left hy
    | smul c x _ hx => rw [map_smul]; exact hx.smul_left c
  | zero => rw [Fiber.jF, RealEvenData.jc_zero]; exact Commute.zero_right _
  | add x y _ _ hx hy => rw [Fiber.jF, RealEvenData.jc_add]; exact hx.add_right hy
  | smul c x _ hx => rw [Fiber.jF, RealEvenData.jc_smul]; exact hx.smul_right _

theorem fiberAlg_orderZero : ∀ a ∈ fiberAlg N, ∀ b ∈ fiberAlg N, Commute a ((fiberMF N).jF b) :=
  span_commute LinearMap.id (by
    rintro _ ⟨⟨m, a⟩, rfl⟩ _ ⟨⟨n, b⟩, rfl⟩
    simp only [LinearMap.id_apply]; rw [fiber_jF_pM]; exact pM_orderZero m nᴴ a (star b))

/-- `X ↦ δX − Xδ` as a linear map. -/
noncomputable def commL (δ : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →ₗ[ℂ]
      Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun X := δ * X - X * δ
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

theorem fiberAlg_orderOne_nab (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) :
    ∀ a ∈ fiberAlg N, ∀ b ∈ fiberAlg N, Commute (vacNab L μ * a - a * vacNab L μ) ((fiberMF N).jF b) :=
  span_commute (commL (vacNab L μ)) (by
    rintro _ ⟨⟨m, a⟩, rfl⟩ _ ⟨⟨n, b⟩, rfl⟩
    show Commute (vacNab L μ * pM m a - pM m a * vacNab L μ) _
    rw [fiber_jF_pM]; exact vacNab_orderOne L μ m nᴴ a (star b))

theorem fiberAlg_mul {x y : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ fiberAlg N)
    (hy : y ∈ fiberAlg N) : x * y ∈ fiberAlg N := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨⟨m, a⟩, rfl⟩ := hx'; obtain ⟨⟨n, b⟩, rfl⟩ := hy'
      have : pM m a * pM n b = pM (m * n) (a * b) := by
        simp only [pM, ← mul_kronecker_mul, Matrix.mul_one, piF_mul]
      rw [this]; exact pM_mem _ _
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hy
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

theorem fiberAlg_comm_nab (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hx : x ∈ fiberAlg N) :
    vacNab L μ * x - x * vacNab L μ ∈ fiberAlg N := by
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨⟨n, b⟩, rfl⟩ := hx'
    show vacNab L μ * pM n b - pM n b * vacNab L μ ∈ fiberAlg N
    rw [vacNab_comm]; exact pM_mem _ _
  | zero => simp
  | add x y _ _ hx hy =>
    have e : vacNab L μ * (x + y) - (x + y) * vacNab L μ =
        (vacNab L μ * x - x * vacNab L μ) + (vacNab L μ * y - y * vacNab L μ) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [e]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : vacNab L μ * (c • x) - (c • x) * vacNab L μ = c • (vacNab L μ * x - x * vacNab L μ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e]; exact Submodule.smul_mem _ c hx

theorem fmat_one : fmat 1 = 1 := by
  ext v u
  show ccoef v (cu u) = (1 : Matrix (Fin 32) (Fin 32) ℂ) v u
  rw [ccoef_cu, Matrix.one_apply]; simp only [eq_comm]

theorem piF_one : piF 1 = 1 := by
  have : bimodLCCM 1 = 1 := LinearMap.ext fun x => by
    show (piWeak 1 * x.1, piColour 1 * x.2) = x
    rw [map_one, map_one, Matrix.one_mul, Matrix.one_mul]
  rw [piF, this, fmat_one]

theorem pM_one_one : pM (1 : Matrix (Fin N) (Fin N) ℂ) 1 = 1 := by
  rw [pM, piF_one, one_kronecker_one, one_kronecker_one]

/-! ### Covariance on any `*`-subalgebra of the carrier -/

section Sub
variable (S : StarSubalgebra ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ))

theorem StarSubalgebra.conjTranspose_mem' {x : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hx : x ∈ S) : xᴴ ∈ S := by
  have := star_mem hx; rwa [star_eq_conjTranspose] at this

/-- ★★ **Gauge covariance on any `*`-subalgebra `S` of the carrier** that is closed under `[∇⁰_μ, ·]`. For a unitary
`u ∈ S` and `A ∈ S`: `U (∇⁰_μ + A + JAJ⁻¹) U* = ∇⁰_μ + A′ + JA′J⁻¹` with `A′ = uAu* + u[∇⁰_μ, u*] ∈ S`, anti-Hermitian
when `A` is. The complex model is `S = fiberAlg` (`vac_gauge_covariance`); the real form is `S = realAlg`
(`real_gauge_covariance`). -/
theorem gauge_covariance_sub (hS : ∀ x ∈ S, x ∈ fiberAlg N) (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (hL : ∀ μ, (L μ)ᴴ = -L μ) (μ : Fin 4) (hδ : ∀ x ∈ S, vacNab L μ * x - x * vacNab L μ ∈ S)
    {u A : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hu : u ∈ S) (hU : u * uᴴ = 1)
    (hA : A ∈ S) :
    let A' := u * A * uᴴ + u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ)
    u * (fiberMF N).jF u * (vacNab L μ + A + (fiberMF N).jF A) * (u * (fiberMF N).jF u)ᴴ =
        vacNab L μ + A' + (fiberMF N).jF A' ∧ A' ∈ S ∧ (Aᴴ = -A → A'ᴴ = -A') := by
  intro A'
  have huh := StarSubalgebra.conjTranspose_mem' S hu
  have hu' := hS u hu; have huh' := hS _ huh; have hA' := hS A hA
  have hF := vacFields L hL (D := 0) IsCCMDirac.zero
  have hδJ : (fiberMF N).toData.jc (vacNab L μ) = vacNab L μ := (fiberMF N).toData.jc_eq_of _ _ (hF.nab_J μ)
  refine ⟨gauge_covariance (fiberMF N).toData hU hδJ (fiberAlg_orderZero u hu' u hu')
    (fiberAlg_orderZero u hu' uᴴ huh') (fiberAlg_orderOne_nab L μ u hu' uᴴ huh') (fiberAlg_orderZero A hA' u hu')
    (fiberAlg_orderZero u hu' A hA'), ?_, ?_⟩
  · exact S.add_mem (S.mul_mem (S.mul_mem hu hA) huh) (S.mul_mem hu (hδ _ huh))
  · intro hAa
    have hc : u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ) = u * vacNab L μ * uᴴ - vacNab L μ := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    show (u * A * uᴴ + u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ))ᴴ = -(u * A * uᴴ + u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ))
    rw [hc, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_mul, conjTranspose_conjTranspose, hAa, hF.nab_anti μ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel

end Sub

/-- The complex carrier as a `*`-subalgebra. -/
noncomputable def fiberAlgStar (N : ℕ) :
    StarSubalgebra ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) where
  carrier := fiberAlg N
  mul_mem' := fiberAlg_mul
  one_mem' := by rw [← pM_one_one]; exact pM_mem _ _
  add_mem' := (fiberAlg N).add_mem
  zero_mem' := (fiberAlg N).zero_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (fiberAlg N).smul_of_tower_mem r (by rw [← pM_one_one]; exact pM_mem _ _)
  star_mem' hx := by rw [star_eq_conjTranspose]; exact fiberAlg_star hx

/-- ★★ **`P4`: gauge covariance of the model**, the instance `S = fiberAlg` of `gauge_covariance_sub`. -/
theorem vac_gauge_covariance (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) (μ : Fin 4)
    {u A : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hu : u ∈ fiberAlg N)
    (hU : u * uᴴ = 1) (hA : A ∈ fiberAlg N) :
    let A' := u * A * uᴴ + u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ)
    u * (fiberMF N).jF u * (vacNab L μ + A + (fiberMF N).jF A) * (u * (fiberMF N).jF u)ᴴ =
        vacNab L μ + A' + (fiberMF N).jF A' ∧ A' ∈ fiberAlg N ∧ (Aᴴ = -A → A'ᴴ = -A') :=
  gauge_covariance_sub (fiberAlgStar N) (fun _ hx => hx) L hL μ (fun _ hx => fiberAlg_comm_nab L μ hx) hu hU hA

/-- The Yang–Mills term of the model is invariant under these gauge transformations. -/
theorem vac_ym_gauge_invariant {u : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hU : u * uᴴ = 1) (nab : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    let W := u * (fiberMF N).jF u
    ymSum (fun μ ν => nsq (curv (fun μ => W * nab μ * Wᴴ) μ ν)) = ymSum (fun μ ν => nsq (curv nab μ ν)) :=
  ym_gauge_invariant (mul_eq_one_comm.mp (gauge_unitary (fiberMF N).toData hU)) nab

/-! ## The Higgs sector -/

theorem fiberAlg_orderOne_phi {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) :
    ∀ a ∈ fiberAlg N, ∀ b ∈ fiberAlg N, Commute (vacPhi N D * a - a * vacPhi N D) ((fiberMF N).jF b) :=
  span_commute (commL (vacPhi N D)) (by
    rintro _ ⟨⟨m, a⟩, rfl⟩ _ ⟨⟨n, b⟩, rfl⟩
    show Commute (vacPhi N D * pM m a - pM m a * vacPhi N D) _
    rw [fiber_jF_pM]; exact vacPhi_orderOne h m nᴴ a (star b))

/-- The Higgs carrier `span {x[Φ⁰, y] : x, y ∈ fiberAlg}` (`L(M_N) ⊗ Ω¹_{D_F}`). -/
noncomputable def higgsAlg (N : ℕ) (D : HFGen →ₗ[ℝ] HFGen) :
    Submodule ℂ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  Submodule.span ℂ {H | ∃ x ∈ fiberAlg N, ∃ y ∈ fiberAlg N, H = x * (vacPhi N D * y - y * vacPhi N D)}

theorem higgs_mem {D : HFGen →ₗ[ℝ] HFGen} {x y : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hx : x ∈ fiberAlg N) (hy : y ∈ fiberAlg N) : x * (vacPhi N D * y - y * vacPhi N D) ∈ higgsAlg N D :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

section Higgs
variable {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D)
  {u : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}

include h in
theorem vacPhi_jF : (fiberMF N).jF (vacPhi N D) = vacPhi N D :=
  (fiberMF N).toData.jc_eq_of _ _ (vacFields (fun _ => 0) (fun _ => by simp) h).Φ_J

include h in
/-- Higgs fields commute with the opposite algebra. -/
theorem higgs_commute_opp (hu : u ∈ fiberAlg N) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsAlg N D) : Commute H ((fiberMF N).jF u) := by
  induction hH using Submodule.span_induction with
  | mem H hH' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hH'
    exact (fiberAlg_orderZero x hx u hu).mul_left (fiberAlg_orderOne_phi h y hy u hu)
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul c x _ hx => exact hx.smul_left c

include h in
/-- The algebra commutes with `J`-images of Higgs fields (Jacobi). -/
theorem commute_jF_higgs (hu : u ∈ fiberAlg N) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsAlg N D) : Commute u ((fiberMF N).jF H) := by
  induction hH using Submodule.span_induction with
  | mem H hH' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hH'
    have e : (fiberMF N).jF (x * (vacPhi N D * y - y * vacPhi N D)) =
        (fiberMF N).jF x * (vacPhi N D * (fiberMF N).jF y - (fiberMF N).jF y * vacPhi N D) := by
      simp only [Fiber.jF, RealEvenData.jc_mul, RealEvenData.jc_sub]
      rw [show (fiberMF N).toData.jc (vacPhi N D) = vacPhi N D from vacPhi_jF h]
    rw [e]
    exact (fiberAlg_orderZero u hu x hx).mul_right
      (jacobi_commute (fiberAlg_orderOne_phi h u hu y hy) (fiberAlg_orderZero u hu y hy)).symm
  | zero => rw [Fiber.jF, RealEvenData.jc_zero]; exact Commute.zero_right _
  | add x y _ _ hx hy => rw [Fiber.jF, RealEvenData.jc_add]; exact hx.add_right hy
  | smul c x _ hx => rw [Fiber.jF, RealEvenData.jc_smul]; exact hx.smul_right _

/-- Conjugating a Higgs field by a carrier unitary stays in the Higgs carrier (Leibniz). -/
theorem higgs_conj_mem (hu : u ∈ fiberAlg N) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsAlg N D) : u * H * uᴴ ∈ higgsAlg N D := by
  have huh := fiberAlg_star hu
  induction hH using Submodule.span_induction with
  | mem H hH' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hH'
    have e : u * (x * (vacPhi N D * y - y * vacPhi N D)) * uᴴ =
        (u * x) * (vacPhi N D * (y * uᴴ) - (y * uᴴ) * vacPhi N D) -
          (u * x * y) * (vacPhi N D * uᴴ - uᴴ * vacPhi N D) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e]
    exact Submodule.sub_mem _ (higgs_mem (fiberAlg_mul hu hx) (fiberAlg_mul hy huh))
      (higgs_mem (fiberAlg_mul (fiberAlg_mul hu hx) hy) huh)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c hx

/-- The Higgs carrier of a `*`-subalgebra `S`: the real span of `x[Φ⁰, y]`, `x, y ∈ S`. -/
noncomputable def higgsSpan (S : StarSubalgebra ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ))
    (D : HFGen →ₗ[ℝ] HFGen) : Submodule ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  Submodule.span ℝ {H | ∃ x ∈ S, ∃ y ∈ S, H = x * (vacPhi N D * y - y * vacPhi N D)}

section HiggsSub
variable (S : StarSubalgebra ℝ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ))
  (hS : ∀ x ∈ S, x ∈ fiberAlg N)

include hS in
theorem higgsSpan_le {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsSpan S D) :
    H ∈ higgsAlg N D := by
  induction hH using Submodule.span_induction with
  | mem H hH' => obtain ⟨x, hx, y, hy, rfl⟩ := hH'; exact higgs_mem (hS x hx) (hS y hy)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_of_tower_mem _ r hx

/-- Conjugation by `u ∈ S` keeps `S`'s Higgs carrier (Leibniz and multiplicative closure only). -/
theorem higgsSpan_conj_mem (hu : u ∈ S) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsSpan S D) : u * H * uᴴ ∈ higgsSpan S D := by
  have huh := StarSubalgebra.conjTranspose_mem' S hu
  induction hH using Submodule.span_induction with
  | mem H hH' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hH'
    have e : u * (x * (vacPhi N D * y - y * vacPhi N D)) * uᴴ =
        (u * x) * (vacPhi N D * (y * uᴴ) - (y * uᴴ) * vacPhi N D) -
          (u * x * y) * (vacPhi N D * uᴴ - uᴴ * vacPhi N D) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, S.mul_mem hu hx, _, S.mul_mem hy huh, rfl⟩)
      (Submodule.subset_span ⟨_, S.mul_mem (S.mul_mem hu hx) hy, _, huh, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ r hx

include h hS in
/-- ★★ **Higgs covariance on any `*`-subalgebra `S` of the carrier.** For a unitary `u ∈ S` and `H` in `S`'s Higgs
carrier: `U (Φ⁰ + H + JHJ⁻¹) U* = Φ⁰ + H′ + JH′J⁻¹` with `H′ = uHu* + u[Φ⁰, u*]` in the same carrier, Hermitian when
`H` is. -/
theorem higgs_covariance_sub (hu : u ∈ S) (hU : u * uᴴ = 1)
    {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsSpan S D) :
    let H' := u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
    u * (fiberMF N).jF u * (vacPhi N D + H + (fiberMF N).jF H) * (u * (fiberMF N).jF u)ᴴ =
        vacPhi N D + H' + (fiberMF N).jF H' ∧ H' ∈ higgsSpan S D ∧ (Hᴴ = H → H'ᴴ = H') := by
  intro H'
  have huh := StarSubalgebra.conjTranspose_mem' S hu
  have hu' := hS u hu; have huh' := hS _ huh; have hH' := higgsSpan_le S hS hH
  refine ⟨gauge_covariance (fiberMF N).toData hU (vacPhi_jF h) (fiberAlg_orderZero u hu' u hu')
    (fiberAlg_orderZero u hu' uᴴ huh') (fiberAlg_orderOne_phi h u hu' uᴴ huh') (higgs_commute_opp h hu' hH')
    (commute_jF_higgs h hu' hH'), Submodule.add_mem _ (higgsSpan_conj_mem S hu hH)
      (Submodule.subset_span ⟨u, hu, uᴴ, huh, rfl⟩), ?_⟩
  intro hHh
  have hΦ : (vacPhi N D)ᴴ = vacPhi N D := (vacFields (fun _ => 0) (fun _ => by simp) h).Φ_herm
  have hc : u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D) = u * vacPhi N D * uᴴ - vacPhi N D := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  show (u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D))ᴴ = u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
  rw [hc, conjTranspose_add, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, hHh, hΦ]
  simp only [Matrix.mul_assoc]

end HiggsSub

/-- For the complex carrier the real and complex spans agree: `higgsAlg = higgsSpan fiberAlg`. -/
theorem mem_higgsAlg_iff {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} :
    H ∈ higgsAlg N D ↔ H ∈ higgsSpan (fiberAlgStar N) D := by
  constructor
  · intro hH
    induction hH using Submodule.span_induction with
    | mem H hH' => exact Submodule.subset_span hH'
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x hx0 hx =>
      clear hx0
      induction hx using Submodule.span_induction with
      | mem H hH' =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hH'
        refine Submodule.subset_span ⟨c • x, (fiberAlg N).smul_mem c hx, y, hy, ?_⟩
        rw [Matrix.smul_mul]
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx
  · exact higgsSpan_le (fiberAlgStar N) (fun _ hx => hx)

include h in
/-- ★★ **Higgs covariance of the model**, the instance `S = fiberAlg` of `higgs_covariance_sub`. -/
theorem vac_higgs_covariance (hu : u ∈ fiberAlg N) (hU : u * uᴴ = 1)
    {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsAlg N D) :
    let H' := u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
    u * (fiberMF N).jF u * (vacPhi N D + H + (fiberMF N).jF H) * (u * (fiberMF N).jF u)ᴴ =
        vacPhi N D + H' + (fiberMF N).jF H' ∧ H' ∈ higgsAlg N D ∧ (Hᴴ = H → H'ᴴ = H') := by
  obtain ⟨e, hm, hh⟩ := higgs_covariance_sub h (fiberAlgStar N) (fun _ hx => hx) hu hU (mem_higgsAlg_iff.1 hH)
  exact ⟨e, mem_higgsAlg_iff.2 hm, hh⟩

include h in
/-- ★★★ **Gauge covariance of the whole fluctuated `D_A`.** A carrier unitary `u` maps the Clifford-form operator
with `∇_μ = ad(L_μ) ⊗ 1 + A_μ + JA_μJ⁻¹` (`A_μ ∈ fiberAlg`) and `Φ = Φ⁰ + H + JHJ⁻¹` (`H ∈ higgsAlg`) to the operator of
the same form with `A′_μ = uA_μu* + u[∇⁰_μ, u*]` and `H′ = uHu* + u[Φ⁰, u*]`. -/
theorem vac_DA_gauge_covariance (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) (hu : u ∈ fiberAlg N)
    (hU : u * uᴴ = 1) (A : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (hA : ∀ μ, A μ ∈ fiberAlg N) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsAlg N D) :
    let W := u * (fiberMF N).jF u
    let A' := fun μ => u * A μ * uᴴ + u * (vacNab L μ * uᴴ - uᴴ * vacNab L μ)
    let H' := u * H * uᴴ + u * (vacPhi N D * uᴴ - uᴴ * vacPhi N D)
    ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) *
        cliffD (fun μ => vacNab L μ + A μ + (fiberMF N).jF (A μ)) (vacPhi N D + H + (fiberMF N).jF H) *
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W)ᴴ =
      cliffD (fun μ => vacNab L μ + A' μ + (fiberMF N).jF (A' μ)) (vacPhi N D + H' + (fiberMF N).jF H') := by
  intro W A' H'
  rw [← cliffD_conj]
  congr 1
  · funext μ; exact (vac_gauge_covariance L hL μ hu hU (hA μ)).1
  · exact (vac_higgs_covariance h hu hU hH).1

include h in
/-- ★★ **Order one for the whole fluctuated `D_A`**, with each `A_μ` anywhere in the carrier `fiberAlg` (not only an
inner one-form, as in `fuzzyFluct_orderOne`) and `H ∈ higgsAlg`: `[[D_A, a], J b J⁻¹] = 0` for all `a, b ∈ fiberAlg`.
Through `cliffD_orderOne`: the vacuum parts by `fiberAlg_orderOne_nab` and `fiberAlg_orderOne_phi`; `A_μ` and `H`
commute with the opposite algebra (`fiberAlg_orderZero`, `higgs_commute_opp`); `a` commutes with `JA_μJ⁻¹` and
`JHJ⁻¹` (`fiberAlg_orderZero`, `commute_jF_higgs`). No `L_μ` hypothesis is needed. -/
theorem vac_DA_orderOne (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ)
    (A : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (hA : ∀ μ, A μ ∈ fiberAlg N)
    {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hH : H ∈ higgsAlg N D)
    {a b : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (ha : a ∈ fiberAlg N)
    (hb : b ∈ fiberAlg N) :
    Commute
      (cliffD (fun μ => vacNab L μ + A μ + (fiberMF N).jF (A μ)) (vacPhi N D + H + (fiberMF N).jF H) *
          ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ a) -
        ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ a) *
          cliffD (fun μ => vacNab L μ + A μ + (fiberMF N).jF (A μ)) (vacPhi N D + H + (fiberMF N).jF H))
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (fiberMF N).jF b) := by
  have hab := fiberAlg_orderZero a ha b hb
  refine cliffD_orderOne (fun μ => ?_) ?_
  · have hz : (fiberMF N).jF (A μ) * a = a * (fiberMF N).jF (A μ) :=
      (fiberAlg_orderZero a ha (A μ) (hA μ)).eq.symm
    have e : (vacNab L μ + A μ + (fiberMF N).jF (A μ)) * a - a * (vacNab L μ + A μ + (fiberMF N).jF (A μ)) =
        (vacNab L μ * a - a * vacNab L μ) + (A μ * a - a * A μ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, hz]; abel
    rw [e]
    have hAb := fiberAlg_orderZero (A μ) (hA μ) b hb
    exact (fiberAlg_orderOne_nab L μ a ha b hb).add_left ((hAb.mul_left hab).sub_left (hab.mul_left hAb))
  · have hz : (fiberMF N).jF H * a = a * (fiberMF N).jF H := (commute_jF_higgs h ha hH).eq.symm
    have e : (vacPhi N D + H + (fiberMF N).jF H) * a - a * (vacPhi N D + H + (fiberMF N).jF H) =
        (vacPhi N D * a - a * vacPhi N D) + (H * a - a * H) := by
      simp only [Matrix.add_mul, Matrix.mul_add, hz]; abel
    rw [e]
    have hHb := higgs_commute_opp h hb hH
    exact (fiberAlg_orderOne_phi h a ha b hb).add_left ((hHb.mul_left hab).sub_left (hab.mul_left hHb))

end Higgs

end CCM.Fuzzy
