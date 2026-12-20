import CCM.NCG.ElectricCharge
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The group level of `F`, one generation: `SU(A_F)` and CCM's exact sequence at `N = 1`

Pre-registration: agent-workspace `Formalization/References/gauge_group_G_preregistration.md` (12-19), built on Brody's
go of 12-19. This file is S1–S3 (P1–P4, G-W1, G-W2); `GaugeAction.lean` is S4–S6.

**Sources** (as read 12-19, design §0). CCM 2006 (hep-th/0610241) Def 2.13: `SU(A_F) = {u ∈ U(A_F) : det(u) = 1}`, with
`det` of the action on `H_F`. Prop 2.16(1): up to a finite abelian group, `SU(A_F) ∼ U(1) × SU(2) × SU(3)`. (2.28)–(2.29):
the map `(λ, m) ↦ (λ³, λ⁻¹m)` with kernel `μ₃`, and the last map `λ det m` onto `μ₁₂`. Rem 2.17: `μ₃` comes from the centre
of colour and `μ₁₂` from three generations. **At `N = 1` the last term is `μ₄`**: CCM's `det(u) = (λ det m)^{4N}`.

## Predictions (verbatim from the pre-registration §1)

## 1. Predictions

The builder copies this list verbatim into the header of the first §G file. A refuting outcome is any kernel, cokernel or
value other than the one stated.

- **P1.** For `u = (λ, q, m)` unitary, `det_{H_F} π(u) = (λ·det m)⁴`. *Refuted by* any other exponent, or a dependence on
  `q`.
- **P2.** `φ(w, q, g) = (w³, q, w̄·g)` is a group homomorphism `U(1) × SU(2) × SU(3) → U(A_F)` with kernel
  `{(w, 1, w·1₃) : w³ = 1} ≅ μ₃` (CCM (2.28)).
- **P3.** `range φ = SU(A_F) ∩ ker χ`, where `χ(u) = λ·det m`.
- **P4.** `χ` maps `SU(A_F)` **onto `μ₄`**. This is the one-generation form of CCM's `μ₁₂`; their `12 = 4N` with
  `N = 3`. Exactness then reads `1 → μ₃ → U(1) × SU(2) × SU(3) → SU(A_F) → μ₄ → 1`.
  - *Refuted by* a cokernel `μ₁₂`, `μ₂` or trivial.
  - **G-W1:** `(e^{iπ/6}, 1, 1)` satisfies CCM's `N = 3` condition (`(λ det m)¹² = 1`) but is not in `SU(A_F)`.
  - **G-W2:** `(i, 1, 1) ∈ SU(A_F)` and `χ` has order 4 on it.
- **P5.** `Ad(u) = π(u)π°(u*)`, as a homomorphism `U(A_F) → GL_ℝ(H_F)`, has kernel exactly `{1, −1}`.
- **P6.** `ker(Ad ∘ φ) = {(w, w³, w⁴·1₃) : w⁶ = 1} ≅ ℤ/6`. **G-W3:** `w = e^{iπ/3}` gives
  `(e^{iπ/3}, −1, e^{4πi/3}·1₃)`, which lies in this kernel and not in `ker φ`.
  - *Refuted by* `ℤ/3`, `ℤ/2`, `ℤ/12` or a non-cyclic kernel.
- **P7.** `Ad(φ(w, 1, 1))` scales particle entry `(i, j)` by `w^{yExp(node i j)}`, where
  `yExp = (−3, 1, 0, −6, 4, −2) = 3·hyp`. That is `w^{3Y}` (`Q = T₃ + Y/2`), which is Baez–Huerta's `α^{6Y}` in their
  normalization `Q = T₃ + Y`. `SU(2)` acts by `quatM2 q` on the particle rows `↑L, ↓L` only, and by `(quatM2 q)ᴴ` on the
  matching antiparticle columns. `SU(3)` acts on the particle colour columns by `x ↦ x·colourMat 1 gᴴ`, so the colour
  vector transforms by `ḡ`.
- **P8 (G-W4).** With `ζ = e^{iπ/7}` (`ζ¹² ≠ 1`), `Ad(1, 1, ζ·1₃) ∉ Ad(SU(A_F))`: unimodularity removes the phase on the
  quark lines.
- **P9 (G-W5).** `Ad(i, 1, 1) ∈ Ad(SU(A_F))` but `∉ Ad(range φ)`, so the finite quotient contains elements outside the
  Standard Model group.
-/

namespace Compatibility.NCG

open Matrix

/-! ## S1. The determinant -/

noncomputable abbrev UAF := unitary AFinite

/-- The columns of a square matrix, as a `ℂ`-linear equivalence. -/
noncomputable def colsEquiv (n : Type*) [Fintype n] [DecidableEq n] : Matrix n n ℂ ≃ₗ[ℂ] (n → n → ℂ) where
  toFun X := fun j i => X i j
  invFun f := Matrix.of fun i j => f j i
  map_add' X Y := by ext j i; simp
  map_smul' c X := by ext j i; simp
  left_inv X := by ext i j; simp
  right_inv f := by ext j i; simp

/-- **`det(X ↦ AX) = (det A)ⁿ`** on `Mₙ(ℂ)`: left multiplication acts column by column. Not at the pin
(`LinearMap.det_mulLeft` is the scalar case only). -/
theorem det_mulLeft_matrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    LinearMap.det (LinearMap.mulLeft ℂ A : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = A.det ^ Fintype.card n := by
  have h : ((colsEquiv n : Matrix n n ℂ →ₗ[ℂ] (n → n → ℂ)) ∘ₗ LinearMap.mulLeft ℂ A ∘ₗ
      ((colsEquiv n).symm : (n → n → ℂ) →ₗ[ℂ] Matrix n n ℂ)) =
      LinearMap.pi (fun j => (Matrix.toLin' A).comp (LinearMap.proj j)) := by
    ext f j i
    simp [colsEquiv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← LinearMap.det_conj (LinearMap.mulLeft ℂ A) (colsEquiv n), h, LinearMap.det_pi]
  simp [LinearMap.det_toLin', Finset.prod_const, Finset.card_univ]

/-- `det_{H_F} π(a)`, CCM Def 2.13. -/
noncomputable def detH (a : AFinite) : ℂ := LinearMap.det (piC a)

theorem mulLeftRight_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    LinearMap.mulLeftRight ℂ (A, (1 : Matrix n n ℂ)) = LinearMap.mulLeft ℂ A := by
  ext X; simp [LinearMap.mulLeftRight_apply]

theorem detH_eq (a : AFinite) :
    detH a = (weakMat a.1 (quatM2 a.2.1)).det ^ 4 * (colourMat a.1 a.2.2).det ^ 4 := by
  unfold detH piC
  rw [LinearMap.det_prodMap, mulLeftRight_one, mulLeftRight_one, det_mulLeft_matrix, det_mulLeft_matrix]
  simp

theorem det_weakMat (l : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) : (weakMat l Q).det = Q.det * (l * star l) := by
  have h : (Fin.succAbove (1 : Fin 4) (2 : Fin 3)) = 3 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, weakMat, h]
  ring

theorem det_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) : (colourMat l m).det = l * m.det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, colourMat]

theorem det_quatM2 (q : Quaternion ℝ) : (quatM2 q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  obtain ⟨e00, e10, e01, e11⟩ := quatM2_entries q
  rw [Matrix.det_fin_two, e00, e10, e01, e11, Quaternion.normSq_def']
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Components of a unitary of `A_F`. -/
theorem unitary_parts (u : UAF) :
    star (u : AFinite).1 * (u : AFinite).1 = 1 ∧ Quaternion.normSq (u : AFinite).2.1 = 1 ∧
      star (u : AFinite).2.2 * (u : AFinite).2.2 = 1 := by
  have h := Unitary.star_mul_self_of_mem u.2
  refine ⟨congrArg Prod.fst h, ?_, congrArg (fun z => z.2.2) h⟩
  have hq : star (u : AFinite).2.1 * (u : AFinite).2.1 = 1 := congrArg (fun z => z.2.1) h
  rw [Quaternion.star_mul_self] at hq
  simpa using congrArg (fun z : Quaternion ℝ => z.re) hq

/-- ★ **P1.** `det_{H_F} π(u) = (λ · det m)⁴` for every unitary `u = (λ, q, m)`. -/
theorem detH_unitary (u : UAF) : detH u = ((u : AFinite).1 * (u : AFinite).2.2.det) ^ 4 := by
  obtain ⟨hl, hq, -⟩ := unitary_parts u
  rw [detH_eq, det_weakMat, det_quatM2, hq, det_colourMat, mul_comm _ (star _), hl]
  simp [mul_pow]

/-! ## S2. `SU(A_F)` and `χ` -/

theorem det_unitary_part (u : UAF) : star (u : AFinite).2.2.det * (u : AFinite).2.2.det = 1 := by
  obtain ⟨-, -, hm⟩ := unitary_parts u
  rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
  rw [show (u : AFinite).2.2ᴴ = star (u : AFinite).2.2 from rfl, hm, Matrix.det_one]

theorem chiF_inv_aux (u : UAF) :
    (u : AFinite).1 * (u : AFinite).2.2.det * (star (u : AFinite).1 * star (u : AFinite).2.2.det) = 1 := by
  obtain ⟨hl, -, -⟩ := unitary_parts u
  have hd := det_unitary_part u
  linear_combination (star (u : AFinite).2.2.det * (u : AFinite).2.2.det) * hl + hd

/-- `χ(u) = λ · det m`, as a unit. -/
noncomputable def chiF : UAF →* ℂˣ where
  toFun u := ⟨(u : AFinite).1 * (u : AFinite).2.2.det, star (u : AFinite).1 * star (u : AFinite).2.2.det,
    chiF_inv_aux u, by rw [mul_comm]; exact chiF_inv_aux u⟩
  map_one' := by ext; simp
  map_mul' u v := by
    ext
    simp only [Submonoid.coe_mul, Units.val_mul, Units.val_mk, Prod.fst_mul, Prod.snd_mul, Matrix.det_mul]
    ring

@[simp] theorem chiF_val (u : UAF) : (chiF u : ℂ) = (u : AFinite).1 * (u : AFinite).2.2.det := rfl

theorem detH_eq_chiF (u : UAF) : detH u = (chiF u : ℂ) ^ 4 := by rw [detH_unitary, chiF_val]

/-- `det_{H_F} π(u)` as a homomorphism to `ℂˣ`. -/
noncomputable def detHHom : UAF →* ℂˣ where
  toFun u := Units.mk0 (detH u) (by rw [detH_eq_chiF]; exact pow_ne_zero _ (chiF u).ne_zero)
  map_one' := Units.ext (by
    simp only [Units.val_mk0, Units.val_one]
    rw [detH_eq_chiF 1, map_one]; simp)
  map_mul' u v := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul]
    rw [detH_eq_chiF (u * v), detH_eq_chiF u, detH_eq_chiF v, map_mul, Units.val_mul, mul_pow])

@[simp] theorem detHHom_val (u : UAF) : (detHHom u : ℂ) = detH u := rfl

/-- **`SU(A_F)`**, CCM Def 2.13 verbatim at one generation: `{u | det_{H_F} π(u) = 1}`. -/
noncomputable def SUAF : Subgroup UAF := detHHom.ker

theorem mem_SUAF_iff (u : UAF) : u ∈ SUAF ↔ (chiF u) ^ 4 = 1 := by
  rw [SUAF, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff, detHHom_val, detH_eq_chiF]
  simp

/-- `χ` restricted to `SU(A_F)` lands in `μ₄`. -/
noncomputable def chiSU : SUAF →* rootsOfUnity 4 ℂ :=
  (chiF.comp SUAF.subtype).codRestrict (rootsOfUnity 4 ℂ)
    (fun x => (mem_rootsOfUnity 4 _).2 ((mem_SUAF_iff x).1 x.2))

theorem norm_one_of_pow {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) : star z * z = 1 := by
  have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hn
  rw [Complex.star_def, Complex.conj_mul', h1]; simp

/-- The unitary `(z, 1, 1)` for `|z| = 1`. -/
noncomputable def lamUnit (z : ℂ) (hz : star z * z = 1) : UAF :=
  ⟨(z, 1, 1), by
    have h1 : (starRingEnd ℂ) z * z = 1 := hz
    have h2 : z * (starRingEnd ℂ) z = 1 := by rw [mul_comm]; exact hz
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩ <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [h1, h2]⟩

@[simp] theorem lamUnit_coe (z : ℂ) (hz : star z * z = 1) : ((lamUnit z hz : UAF) : AFinite) = (z, 1, 1) := rfl

@[simp] theorem chiF_lamUnit (z : ℂ) (hz : star z * z = 1) : (chiF (lamUnit z hz) : ℂ) = z := by
  simp [chiF_val]

/-- ★ **P4.** `χ` maps `SU(A_F)` onto `μ₄`. -/
theorem chiSU_surjective : Function.Surjective chiSU := by
  rintro ⟨ζ, hζ⟩
  have h4 : (ζ : ℂ) ^ 4 = 1 := (mem_rootsOfUnity' 4 ζ).1 hζ
  have hz := norm_one_of_pow (by norm_num) h4
  have hmem : lamUnit ζ hz ∈ SUAF := by
    rw [mem_SUAF_iff, Units.ext_iff]; simp [h4]
  refine ⟨⟨lamUnit ζ hz, hmem⟩, ?_⟩
  ext
  simp [chiSU]

/-- `[VW]` **G-W1.** `(e^{iπ/6}, 1, 1)` satisfies CCM's three-generation condition `(λ det m)¹² = 1` but is not in
`SU(A_F)` at one generation: the cokernel is `μ₄`, not `μ₁₂`. -/
theorem not_mem_SUAF_twelfth : ∃ u : UAF, (chiF u) ^ 12 = 1 ∧ u ∉ SUAF := by
  set w : Circle := Circle.exp (Real.pi / 6)
  have hw : star (w : ℂ) * (w : ℂ) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
  refine ⟨lamUnit w hw, ?_, ?_⟩
  · rw [Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, chiF_lamUnit, Units.val_one]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul]
    rw [show ((12 : ℕ) • (Real.pi / 6)) = ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    rw [Circle.exp_int_mul_two_pi]; simp
  · rw [mem_SUAF_iff, Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, chiF_lamUnit, Units.val_one]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul]
    intro h
    have h' : Circle.exp ((4 : ℕ) • (Real.pi / 6)) = 1 := Circle.ext (by simpa using h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h'
    have hpi := Real.pi_pos
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hn
    have : (n : ℝ) * 3 = 1 := by nlinarith
    have hn' : (n : ℤ) * 3 = 1 := by exact_mod_cast this
    omega

/-- `[VW]` **G-W2.** `(i, 1, 1) ∈ SU(A_F)` and `χ` has order 4 on it. -/
theorem orderOf_chiF_I : ∃ u ∈ SUAF, orderOf (chiF u) = 4 := by
  have hI : star Complex.I * Complex.I = 1 := by simp [Complex.conj_I]
  refine ⟨lamUnit Complex.I hI, ?_, ?_⟩
  · rw [mem_SUAF_iff, Units.ext_iff]; simp [Complex.I_pow_four]
  · rw [← orderOf_units, chiF_lamUnit]
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨Complex.I_pow_four, fun m hm hm0 => ?_⟩
    interval_cases m <;> norm_num [pow_succ, Complex.ext_iff]

/-! ## S3. `φ` and the exact sequence -/

theorem circle_star_mul (w : Circle) : star (w : ℂ) * (w : ℂ) = 1 := by
  rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp

/-- A complex number of modulus one, as a point of the circle. -/
theorem circle_exp_arg_coe {z : ℂ} (hz : ‖z‖ = 1) : ((Circle.exp (Complex.arg z) : Circle) : ℂ) = z := by
  rw [Circle.coe_exp]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
  simp

/-- `U(1) × SU(2) × SU(3)`: the circle, the unit quaternions, `SU(3)`. -/
abbrev SMGroup := Circle × unitary (Quaternion ℝ) × Matrix.specialUnitaryGroup (Fin 3) ℂ

theorem su3_star_mul (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    star (g : Matrix (Fin 3) (Fin 3) ℂ) * (g : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

theorem su3_det (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) : (g : Matrix (Fin 3) (Fin 3) ℂ).det = 1 :=
  (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2

/-- The value of `φ` in `A_F`: `(w³, q, w̄ · g)`. -/
noncomputable def phiVal (x : SMGroup) : AFinite :=
  ((x.1 : ℂ) ^ 3, (x.2.1 : Quaternion ℝ), star (x.1 : ℂ) • (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ))

theorem phiVal_mem (x : SMGroup) : phiVal x ∈ unitary AFinite := by
  have hw := circle_star_mul x.1
  have hw' : (x.1 : ℂ) * star (x.1 : ℂ) = 1 := by rw [mul_comm]; exact hw
  have hq := Unitary.star_mul_self_of_mem x.2.1.2
  have hq' := Unitary.mul_star_self_of_mem x.2.1.2
  have hg := su3_star_mul x.2.2
  have hg' : (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) * star (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) = 1 :=
    Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp x.2.2.2).1
  rw [Unitary.mem_iff]
  refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · simp only [phiVal, Prod.fst_mul, Prod.fst_star, star_pow, Prod.fst_one]
    rw [← mul_pow, hw, one_pow]
  · exact hq
  · simp only [phiVal, Prod.snd_mul, Prod.snd_star, star_smul, Prod.snd_one, smul_mul_smul_comm, star_star, hg]
    rw [mul_comm, hw, one_smul]
  · simp only [phiVal, Prod.fst_mul, Prod.fst_star, star_pow, Prod.fst_one]
    rw [← mul_pow, hw', one_pow]
  · exact hq'
  · simp only [phiVal, Prod.snd_mul, Prod.snd_star, star_smul, Prod.snd_one, smul_mul_smul_comm, star_star, hg']
    rw [hw, one_smul]

/-- **`φ(w, q, g) = (w³, q, w̄ · g)`**, CCM (2.28) (`(λ, m) ↦ (λ³, λ⁻¹ m)`) with the `SU(2)` factor carried along. -/
noncomputable def phi : SMGroup →* UAF where
  toFun x := ⟨phiVal x, phiVal_mem x⟩
  map_one' := by
    ext <;> simp [phiVal]
  map_mul' x y := by
    apply Subtype.ext
    simp only [Submonoid.coe_mul, phiVal, Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, Circle.coe_mul,
      star_mul', smul_mul_smul_comm, mul_pow]

@[simp] theorem phi_coe (x : SMGroup) : ((phi x : UAF) : AFinite) = phiVal x := rfl

/-- ★ **P2, the kernel of `φ`.** -/
theorem mem_ker_phi (x : SMGroup) :
    x ∈ phi.ker ↔ (x.2.1 : Quaternion ℝ) = 1 ∧ (x.1 : ℂ) ^ 3 = 1 ∧
      (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) = (x.1 : ℂ) • 1 := by
  have hw := circle_star_mul x.1
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  simp only [phi_coe, phiVal, Submonoid.coe_one]
  rw [Prod.ext_iff, Prod.ext_iff]
  simp only [Prod.fst_one, Prod.snd_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h1, ?_⟩
    have := congrArg (fun M => (x.1 : ℂ) • M) h3
    simp only [smul_smul] at this
    rw [mul_comm, hw, one_smul] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, h1, ?_⟩
    rw [h3, smul_smul, hw, one_smul]

/-- `χ ∘ φ = 1`. -/
theorem chiF_phi (x : SMGroup) : chiF (phi x) = 1 := by
  have hw := circle_star_mul x.1
  ext
  simp only [chiF_val, phi_coe, phiVal, Matrix.det_smul, Fintype.card_fin, su3_det, mul_one, Units.val_one]
  rw [← mul_pow, mul_comm, hw, one_pow]

/-- `ζ · 1₃` in `SU(3)` for `ζ³ = 1`. -/
theorem smul_one_mem_su3 {ζ : ℂ} (h3 : ζ ^ 3 = 1) :
    ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hz := norm_one_of_pow (by norm_num) h3
  have hz' : ζ * star ζ = 1 := by rw [mul_comm]; exact hz
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [star_smul, star_one, smul_mul_smul_comm, one_mul, hz', one_smul]
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, h3]

/-- The `U(1)` coordinate of `ker φ`, as a cube root of unity. -/
noncomputable def kerPhiHom : phi.ker →* rootsOfUnity 3 ℂ :=
  (Circle.toUnits.comp ((MonoidHom.fst _ _).comp phi.ker.subtype)).codRestrict (rootsOfUnity 3 ℂ)
    (fun x => (mem_rootsOfUnity' 3 _).2 (by simpa using ((mem_ker_phi x.1).1 x.2).2.1))

/-- ★ **P2.** `ker φ ≅ μ₃` (CCM (2.28): the centre of colour, Rem 2.17). -/
noncomputable def kerPhiEquiv : phi.ker ≃* rootsOfUnity 3 ℂ :=
  MulEquiv.ofBijective kerPhiHom ⟨by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : (x.1 : ℂ) = (y.1 : ℂ) := by
      have := congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ)) hxy
      simpa [kerPhiHom] using this
    obtain ⟨hx1, -, hx3⟩ := (mem_ker_phi x).1 hx
    obtain ⟨hy1, -, hy3⟩ := (mem_ker_phi y).1 hy
    apply Subtype.ext
    refine Prod.ext (Circle.ext hxy') (Prod.ext (Subtype.ext (hx1.trans hy1.symm)) (Subtype.ext ?_))
    rw [hx3, hy3, hxy'],
  by
    rintro ⟨ζ, hζ⟩
    have h3 : (ζ : ℂ) ^ 3 = 1 := (mem_rootsOfUnity' 3 ζ).1 hζ
    have hn : ‖(ζ : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h3 (by norm_num)
    set w : Circle := Circle.exp (Complex.arg (ζ : ℂ))
    have hw : (w : ℂ) = ζ := circle_exp_arg_coe hn
    let x : SMGroup := (w, 1, ⟨(ζ : ℂ) • 1, smul_one_mem_su3 h3⟩)
    have hx : x ∈ phi.ker := by
      rw [mem_ker_phi]
      exact ⟨rfl, by rw [hw, h3], by simp [x, hw]⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    simp [kerPhiHom, x, hw]⟩

/-- ★ **P3.** `range φ = SU(A_F) ∩ ker χ`. -/
theorem range_phi : phi.range = SUAF ⊓ chiF.ker := by
  ext u
  simp only [MonoidHom.mem_range, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨?_, chiF_phi x⟩
    rw [mem_SUAF_iff, chiF_phi, one_pow]
  · rintro ⟨-, hchi⟩
    have hval : (u : AFinite).1 * (u : AFinite).2.2.det = 1 := by
      have := congrArg Units.val hchi; simpa using this
    obtain ⟨hl, hq, hm⟩ := unitary_parts u
    set l := (u : AFinite).1
    have hlnorm : ‖l‖ = 1 := by
      have h2 : ‖l‖ ^ 2 = 1 := by
        have := hl; rw [Complex.star_def, Complex.conj_mul'] at this; exact_mod_cast this
      nlinarith [norm_nonneg l]
    -- the cube root
    set w : Circle := Circle.exp (Complex.arg l / 3)
    have hw3 : (w : ℂ) ^ 3 = l := by
      rw [← Circle.coe_pow, ← Circle.exp_nsmul,
        show ((3 : ℕ) • (Complex.arg l / 3)) = Complex.arg l by simp; ring, circle_exp_arg_coe hlnorm]
    have hw := circle_star_mul w
    -- the quaternion
    have hqmem : (u : AFinite).2.1 ∈ unitary (Quaternion ℝ) := by
      have h := Unitary.star_mul_self_of_mem u.2
      have h' := Unitary.mul_star_self_of_mem u.2
      exact Unitary.mem_iff.mpr ⟨congrArg (fun z => z.2.1) h, congrArg (fun z => z.2.1) h'⟩
    -- the SU(3) element `w • m`
    have hgmem : (w : ℂ) • (u : AFinite).2.2 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · have h := Unitary.star_mul_self_of_mem u.2
        have h' := Unitary.mul_star_self_of_mem u.2
        have hw' : (w : ℂ) * star (w : ℂ) = 1 := by rw [mul_comm]; exact hw
        rw [Matrix.mem_unitaryGroup_iff]
        rw [star_smul, smul_mul_smul_comm, hw', one_smul]
        exact congrArg (fun z => z.2.2) h'
      · rw [Matrix.det_smul, Fintype.card_fin, hw3, hval]
    refine ⟨(w, ⟨(u : AFinite).2.1, hqmem⟩, ⟨(w : ℂ) • (u : AFinite).2.2, hgmem⟩), ?_⟩
    apply Subtype.ext
    simp only [phi_coe, phiVal]
    refine Prod.ext hw3 (Prod.ext rfl ?_)
    simp only
    rw [smul_smul, hw, one_smul]

/-- Exactness at `SU(A_F)`: `ker (χ|_{SU(A_F)}) = range φ`. -/
theorem ker_chiSU : chiSU.ker = phi.range.subgroupOf SUAF := by
  ext x
  rw [Subgroup.mem_subgroupOf, range_phi, MonoidHom.mem_ker, Subgroup.mem_inf, MonoidHom.mem_ker]
  constructor
  · intro h
    refine ⟨x.2, ?_⟩
    have := congrArg (fun z : rootsOfUnity 4 ℂ => (z : ℂˣ)) h
    simpa [chiSU] using this
  · rintro ⟨-, h⟩
    apply Subtype.ext
    simpa [chiSU] using h

end Compatibility.NCG
