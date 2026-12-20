import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Star.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Real dimension of skew-adjoint matrices over a real star module (link 5, real form)

`finrank_skewMatrix`: for a finite-dimensional real star module `B`,

    dim_ℝ {M ∈ M_N(B) : M* = −M} · 2 = N(N − 1) · dim_ℝ B + 2N · dim_ℝ {b : b* = −b}.

A skew matrix is a free choice of the strictly upper entries plus a skew diagonal (`skewMatEquiv`). With
`B = A_F = ℂ × ℍ × M₃(ℂ)` (`finrank_AFinite = 24`, `finrank_skew_AFinite = 13`) this is `12N² + N`, which is
`dim (u(N) ⊕ sp(N) ⊕ u(3N))` (`finrank_skew_matrix_AFinite`). With `B = ℂ` it is `N²`, which is `dim u(N)`.
-/

open Matrix Module

namespace CCM.Fuzzy

/-- Real scalars pass through the quaternion conjugation (not provided by the Mathlib pin). -/
instance quaternion_starModule : StarModule ℝ (Quaternion ℝ) where
  star_smul r q := by ext <;> simp

/-- The skew-adjoint part, as a real submodule. -/
abbrev skewSub (A : Type*) [AddCommGroup A] [Module ℝ A] [StarAddMonoid A] [StarModule ℝ A] : Submodule ℝ A :=
  skewAdjoint.submodule ℝ A

theorem mem_skewSub {A : Type*} [AddCommGroup A] [Module ℝ A] [StarAddMonoid A] [StarModule ℝ A] (x : A) :
    x ∈ skewSub A ↔ star x = -x := skewAdjoint.mem_iff

/-- Strictly upper index pairs. -/
abbrev Upper (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

theorem card_upper_mul_two (N : ℕ) : Fintype.card (Upper N) * 2 = N * (N - 1) := by
  have e : Upper N ≃ Σ j : Fin N, {i : Fin N // i < j} :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun s => ⟨(s.2.1, s.1), s.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hj : ∀ j : Fin N, Fintype.card {i : Fin N // i < j} = j.val := fun j => by
    rw [← Fintype.card_fin_lt_of_le j.isLt.le]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => Fin.lt_iff_val_lt_val)
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [hj]
  rw [Fin.sum_univ_eq_sum_range (fun k => k) N, Finset.sum_range_id_mul_two]

section General
variable (B : Type*) [AddCommGroup B] [Module ℝ B] [StarAddMonoid B] [StarModule ℝ B]

theorem skew_entry {N : ℕ} {M : Matrix (Fin N) (Fin N) B} (h : M ∈ skewSub (Matrix (Fin N) (Fin N) B)) (i j : Fin N) :
    star (M j i) = -M i j := by
  have := congrFun (congrFun ((mem_skewSub M).1 h) i) j
  simpa [Matrix.star_apply] using this

/-- **A skew matrix is its strictly upper entries plus a skew diagonal.** -/
noncomputable def skewMatEquiv (N : ℕ) :
    skewSub (Matrix (Fin N) (Fin N) B) ≃ₗ[ℝ] (Upper N → B) × (Fin N → skewSub B) where
  toFun M := (fun p => M.1 p.1.1 p.1.2,
    fun i => ⟨M.1 i i, (mem_skewSub _).2 (skew_entry B M.2 i i)⟩)
  map_add' M M' := by ext <;> rfl
  map_smul' r M := by ext <;> rfl
  invFun fg := ⟨fun i j => if h : i < j then fg.1 ⟨(i, j), h⟩ else if h' : j < i then -star (fg.1 ⟨(j, i), h'⟩)
      else (fg.2 i).1, by
    rw [mem_skewSub]
    ext i j
    simp only [Matrix.star_apply, Matrix.neg_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [dif_neg (lt_asymm h), dif_pos h, dif_pos h, star_neg, star_star]
    · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _), (mem_skewSub _).1 (fg.2 i).2]
    · rw [dif_pos h, dif_neg (lt_asymm h), dif_pos h, neg_neg]⟩
  left_inv M := by
    ext i j
    simp only
    rcases lt_trichotomy i j with h | rfl | h
    · rw [dif_pos h]
    · rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]
    · rw [dif_neg (lt_asymm h), dif_pos h, skew_entry B M.2 i j, neg_neg]
  right_inv fg := by
    refine Prod.ext (funext fun p => ?_) (funext fun i => Subtype.ext ?_)
    · simp only; rw [dif_pos p.2]
    · simp only; rw [dif_neg (lt_irrefl _), dif_neg (lt_irrefl _)]

variable [FiniteDimensional ℝ B]

/-- ★ **`dim skew M_N(B) · 2 = N(N − 1) dim B + 2N dim skew B`.** -/
theorem finrank_skewMatrix (N : ℕ) :
    finrank ℝ (skewSub (Matrix (Fin N) (Fin N) B)) * 2 =
      N * (N - 1) * finrank ℝ B + 2 * N * finrank ℝ (skewSub B) := by
  rw [(skewMatEquiv B N).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin]
  rw [add_mul, mul_right_comm, card_upper_mul_two]
  ring

end General

/-! ## The finite algebra -/

/-- `ℂ × ℍ × M₃(ℂ)`, written out so the file is independent of the NCG layer. -/
abbrev AF := ℂ × Quaternion ℝ × Matrix (Fin 3) (Fin 3) ℂ

/-- `A_F` is finite-dimensional (stated here, where `Module ℝ ℂ` is Mathlib's own instance; files importing the
Lie-bracket layer use it through `haveI`, see `RangeDimension.lean`). -/
theorem finiteDimensional_AF : FiniteDimensional ℝ AF := inferInstance

theorem finrank_AF : finrank ℝ AF = 24 := by
  rw [Module.finrank_prod, Module.finrank_prod, Complex.finrank_real_complex, Quaternion.finrank_eq_four,
    Module.finrank_matrix, Complex.finrank_real_complex]
  simp

/-- The skew part of a product is the product of the skew parts. -/
noncomputable def skewProdEquiv (A₁ A₂ : Type*) [AddCommGroup A₁] [Module ℝ A₁] [StarAddMonoid A₁]
    [StarModule ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂] [StarAddMonoid A₂] [StarModule ℝ A₂] :
    skewSub (A₁ × A₂) ≃ₗ[ℝ] skewSub A₁ × skewSub A₂ where
  toFun x := (⟨x.1.1, (mem_skewSub _).2 (congrArg Prod.fst ((mem_skewSub _).1 x.2))⟩,
    ⟨x.1.2, (mem_skewSub _).2 (congrArg Prod.snd ((mem_skewSub _).1 x.2))⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨(y.1.1, y.2.1), (mem_skewSub _).2 (Prod.ext ((mem_skewSub _).1 y.1.2) ((mem_skewSub _).1 y.2.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `dim skew (A₁ × A₂) = dim skew A₁ + dim skew A₂` (stated generically: on the concrete product the instance paths
do not unify reducibly, but the generic statement rewrites). -/
theorem finrank_skewSub_prod (A₁ A₂ : Type*) [AddCommGroup A₁] [Module ℝ A₁] [StarAddMonoid A₁] [StarModule ℝ A₁]
    [AddCommGroup A₂] [Module ℝ A₂] [StarAddMonoid A₂] [StarModule ℝ A₂] [FiniteDimensional ℝ A₁]
    [FiniteDimensional ℝ A₂] : finrank ℝ (skewSub (A₁ × A₂)) = finrank ℝ (skewSub A₁) + finrank ℝ (skewSub A₂) := by
  rw [(skewProdEquiv A₁ A₂).finrank_eq, Module.finrank_prod]

theorem finrank_skew_complex : finrank ℝ (skewSub ℂ) = 1 := by
  have e : skewSub ℂ ≃ₗ[ℝ] ℝ :=
    { toFun := fun z => z.1.im
      map_add' := fun _ _ => rfl
      map_smul' := fun r z => Complex.smul_im r z.1
      invFun := fun r => ⟨r * Complex.I, (mem_skewSub _).2 (by simp [Complex.ext_iff])⟩
      left_inv := fun z => by
        have h := (mem_skewSub z.1).1 z.2
        have hre : z.1.re = 0 := by
          have := congrArg Complex.re h
          rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at this; linarith
        exact Subtype.ext (Complex.ext (by simp [hre]) (by simp))
      right_inv := fun r => by simp }
  rw [e.finrank_eq, Module.finrank_self]

theorem finrank_skew_quaternion : finrank ℝ (skewSub (Quaternion ℝ)) = 3 := by
  have e : skewSub (Quaternion ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun q => ![q.1.imI, q.1.imJ, q.1.imK]
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun r q => by ext i; fin_cases i <;> simp
      invFun := fun v => ⟨⟨0, v 0, v 1, v 2⟩, (mem_skewSub _).2 (by ext <;> simp)⟩
      left_inv := fun q => by
        have h := (mem_skewSub q.1).1 q.2
        have hre : q.1.re = 0 := by
          have := congrArg QuaternionAlgebra.re h
          have hn : (-(q.1 : Quaternion ℝ)).re = -(q.1 : Quaternion ℝ).re := QuaternionAlgebra.re_neg _
          rw [Quaternion.re_star, hn] at this; linarith
        exact Subtype.ext (QuaternionAlgebra.ext hre.symm rfl rfl rfl)
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem finrank_skew_matrix_complex (N : ℕ) : finrank ℝ (skewSub (Matrix (Fin N) (Fin N) ℂ)) = N * N := by
  have h := finrank_skewMatrix ℂ N
  rw [Complex.finrank_real_complex, finrank_skew_complex] at h
  rcases N with _ | k
  · simpa using h
  · simp only [Nat.add_sub_cancel] at h; nlinarith [h]

theorem finrank_skew_AF : finrank ℝ (skewSub AF) = 13 := by
  rw [finrank_skewSub_prod, finrank_skewSub_prod, finrank_skew_complex, finrank_skew_quaternion,
    finrank_skew_matrix_complex]

/-- ★★ **`dim_ℝ {M ∈ M_N(A_F) : M* = −M} = 12N² + N`**, the dimension of `u(N) ⊕ sp(N) ⊕ u(3N)`. -/
theorem finrank_skew_matrix_AF (N : ℕ) : finrank ℝ (skewSub (Matrix (Fin N) (Fin N) AF)) = 12 * N * N + N := by
  have h := finrank_skewMatrix AF N
  rw [finrank_AF, finrank_skew_AF] at h
  rcases N with _ | k
  · simpa using h
  · simp only [Nat.add_sub_cancel] at h; nlinarith [h]

/-! ## A trace-type condition with a section cuts exactly `N²` -/

section Cut
variable {B : Type*} [AddCommGroup B] [Module ℝ B] [StarAddMonoid B] [StarModule ℝ B] [FiniteDimensional ℝ B]
  (T : B →ₗ[ℝ] ℂ) (σ : ℂ →ₗ[ℝ] B) (hT : ∀ b, T (star b) = star (T b)) (hσ : ∀ z, σ (star z) = star (σ z))
  (hTσ : ∀ z, T (σ z) = z)

include hT in
theorem mapMatrix_mem_skew {N : ℕ} {M : Matrix (Fin N) (Fin N) B} (hM : M ∈ skewSub (Matrix (Fin N) (Fin N) B)) :
    T.mapMatrix M ∈ skewSub (Matrix (Fin N) (Fin N) ℂ) := by
  rw [mem_skewSub]
  ext i j
  simp only [Matrix.star_apply, LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, ← hT]
  rw [skew_entry B hM i j, map_neg]

include hσ in
theorem sec_mem_skew {N : ℕ} {t : Matrix (Fin N) (Fin N) ℂ} (ht : t ∈ skewSub (Matrix (Fin N) (Fin N) ℂ)) :
    σ.mapMatrix t ∈ skewSub (Matrix (Fin N) (Fin N) B) := by
  rw [mem_skewSub]
  ext i j
  simp only [Matrix.star_apply, LinearMap.mapMatrix_apply, Matrix.map_apply, Matrix.neg_apply, ← hσ]
  rw [skew_entry ℂ ht i j, map_neg]

include hTσ in
theorem mapMatrix_sec {N : ℕ} (t : Matrix (Fin N) (Fin N) ℂ) : T.mapMatrix (σ.mapMatrix t) = t := by
  ext i j; simp [hTσ]

/-- `skew M_N(B) ≅ (skew ∩ ker T) × u(N)`, split by the section. -/
noncomputable def skewKerSplit (N : ℕ) :
    skewSub (Matrix (Fin N) (Fin N) B) ≃ₗ[ℝ]
      ↥(skewSub (Matrix (Fin N) (Fin N) B) ⊓ LinearMap.ker (T.mapMatrix : Matrix (Fin N) (Fin N) B →ₗ[ℝ] _)) ×
        skewSub (Matrix (Fin N) (Fin N) ℂ) where
  toFun M := (⟨M.1 - σ.mapMatrix (T.mapMatrix M.1),
      Submodule.sub_mem _ M.2 (sec_mem_skew σ hσ (mapMatrix_mem_skew T hT M.2)),
      LinearMap.mem_ker.2 (by rw [map_sub, mapMatrix_sec T σ hTσ, sub_self])⟩,
    ⟨T.mapMatrix M.1, mapMatrix_mem_skew T hT M.2⟩)
  map_add' M M' := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [Submodule.coe_add, map_add, Prod.fst_add]; abel
    · simp only [Submodule.coe_add, map_add, Prod.snd_add]
  map_smul' r M := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [Submodule.coe_smul, map_smul, smul_sub, Prod.smul_fst, RingHom.id_apply]
    · simp only [Submodule.coe_smul, map_smul, Prod.smul_snd, RingHom.id_apply]
  invFun kt := ⟨kt.1.1 + σ.mapMatrix kt.2.1, Submodule.add_mem _ kt.1.2.1 (sec_mem_skew σ hσ kt.2.2)⟩
  left_inv M := Subtype.ext (by simp)
  right_inv kt := by
    have hk : T.mapMatrix kt.1.1 = 0 := LinearMap.mem_ker.1 kt.1.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show kt.1.1 + σ.mapMatrix kt.2.1 - σ.mapMatrix (T.mapMatrix (kt.1.1 + σ.mapMatrix kt.2.1)) = kt.1.1
      rw [map_add, hk, zero_add, mapMatrix_sec T σ hTσ, add_sub_cancel_right]
    · show T.mapMatrix (kt.1.1 + σ.mapMatrix kt.2.1) = kt.2.1
      rw [map_add, hk, zero_add, mapMatrix_sec T σ hTσ]

include hT hσ hTσ in
/-- ★ **A trace-type condition with a star-compatible section cuts exactly `N²`.** -/
theorem finrank_skew_ker_add (N : ℕ) :
    finrank ℝ ↥(skewSub (Matrix (Fin N) (Fin N) B) ⊓ LinearMap.ker (T.mapMatrix : Matrix (Fin N) (Fin N) B →ₗ[ℝ] _)) +
      N * N = finrank ℝ (skewSub (Matrix (Fin N) (Fin N) B)) := by
  rw [(skewKerSplit T σ hT hσ hTσ N).finrank_eq, Module.finrank_prod, finrank_skew_matrix_complex]

end Cut

end CCM.Fuzzy
