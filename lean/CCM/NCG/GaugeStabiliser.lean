import CCM.NCG.GaugeAction

/-!
# The gauge stabiliser of `D(Y)` at group level (G4)

Pre-registration: ccm `prereg/stabilisers_and_symmetry.md` (12-19), built on Brody's go of 12-19. Part G4.

## Predictions (verbatim from the pre-registration §1, G4)

Write `ι(z) := ⟨Re z, Im z, 0, 0⟩ ∈ ℍ`, the embedding `ℂ ↪ ℍ` (`quatM2 (ι z) = diag(z, z̄)`).
`GaugeStab Y := {u ∈ U(A_F) : Ad(u)·D(Y) = D(Y)·Ad(u)}`. `HasDirac Y` is `ElectricCharge.lean`'s.

- **P10.** If `HasDirac Y`, then `u = (λ, q, m) ∈ GaugeStab Y ↔ q = ι(λ)`.
  - `m ∈ U(3)` is unconstrained: colour is unbroken.
  - One nonzero coupling suffices. With `Y_ν` or `Y_u` it forces `(quatM2 q)₀₀ = λ` and `(quatM2 q)₁₀ = 0`; with `Y_e` or
    `Y_d`, `(quatM2 q)₁₁ = λ̄` and `(quatM2 q)₀₁ = 0`. Either pair, together with the quaternion form of `quatM2 q`,
    gives `q = ι(λ)`.
  - *Refuted by* a constraint on `m`, or a `q ≠ ι(λ)` in the stabiliser.
- **P11 (G-W6, vacuity).** `GaugeStab (0, 0, 0, 0, R) = ⊤` for every `R`: the Majorana term alone breaks nothing,
  because every `Ad(u)` fixes `ν_R` and `ν̄_R`. This is the group form of Q-W2.
- **P12.** If `HasDirac Y`, then `GaugeStab Y ≃* U(1) × U(3)`, `u ↦ (λ, m)`. This is CCM Rem 2.19's `C_F = {(λ, λ, 0)}`
  made into a theorem: `D` commutes with `u` exactly when `u`'s `ℂ` and `ℍ` parts agree.
- **P13.** Let `ψ : U(1) × SU(3) → U(A_F)`, `ψ(w, g) := φ(w, ι(w³), g)`. Then:
  - (a) `range ψ = GaugeStab Y ⊓ range φ` (for `HasDirac Y`);
  - (b) `ker ψ = ker φ ≅ μ₃`;
  - (c) `ker(Ad ∘ ψ) ≅ ℤ/6`, and `ker(Ad ∘ φ)` lies inside the image of `ψ`'s domain, `(w, g) ↦ (w, ι(w³), g)`.

  So the unbroken group acting on `H_F` is `(U(1) × SU(3))/ℤ₆` in this parametrization, and the Standard Model's `ℤ₆` sits
  entirely inside photon × colour.
  - *Refuted by* `ker(Ad ∘ ψ) ≇ ℤ/6`, or by an element of `ker(Ad ∘ φ)` outside it.
  - Also: `GaugeStab Y ⊓ SUAF = {u : q = ι(λ), (λ det m)⁴ = 1}`.
- **P14 (the photon at group level).** `Ad(ψ(w, 1))` scales particle entry `(i, j)` by `w^{qExp i j}`, with
  `qExp = 6·elCharge ∈ ℤ`: rows `↑` get `(0, 4, 4, 4)`, rows `↓` get `(−6, −2, −2, −2)`, in both chiralities.
  Antiparticles get the inverse. This is the group form of Q1; `w^{6Q}` is integral because `6Q ∈ ℤ`.
- **G-W7.** For `HasDirac Y`, the hypercharge element `φ(w, 1, 1)` with `w³ ∉ ℝ` is not in `GaugeStab Y` (the group
  form of Q-W3), and neither is the `SU(2)` element `φ(1, j, 1)`.
- **G-W8 (the two stabilisers are not nested).**
  - `Ad(ψ(1, g))`, with `g ∈ SU(3)` not diagonal, lies in `GaugeStab Y` for every `Y` but is **not** a triple symmetry:
    it fails to commute with `π°(0, 0, E₁₁)`.
  - The lepton sign `nodePhase (−1, 1, −1, −1, 1, 1)` is a triple symmetry fixing **every** `D(Y)`, and is **not**
    `Ad(u)` for any `u`, because every `Ad(u)` fixes `ν_R`.

**Source.** CCM 2006 Rem 2.19: `D` commutes with `C_F = {(λ, λ, 0)}` "to ensure that the photon will remain massless".
P12 is that remark at group level, with `ℍ`'s copy of `λ` written `ι(λ)`.
-/

namespace Compatibility.NCG

open Matrix

/-! ## A1. `ι`, and `GaugeStab` as a subgroup -/

/-- `ℂ ↪ ℍ`, `z ↦ Re z + Im z · i`. -/
noncomputable def iotaC (z : ℂ) : Quaternion ℝ := ⟨z.re, z.im, 0, 0⟩

theorem quatM2_iotaC (z : ℂ) : quatM2 (iotaC z) = !![z, 0; 0, star z] := by
  rw [quatM2_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [iotaC, qI, qJ, qK, Matrix.algebraMap_eq_diagonal] <;> apply Complex.ext <;> simp

theorem star_iotaC (z : ℂ) : star (iotaC z) = iotaC (star z) := by
  ext <;> simp [iotaC]

/-- `GaugeStab Y`: the `u ∈ U(A_F)` whose gauge action commutes with `D(Y)`. -/
noncomputable def GaugeStab (Y : Yukawa) : Subgroup UAF where
  carrier := {u | Commute (AdH u : Module.End ℝ HFGen) (diracY Y)}
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_setOf_eq, map_mul, Units.val_mul] at hu hv ⊢
    exact hu.mul_left hv
  one_mem' := by simp
  inv_mem' {u} hu := by
    simp only [Set.mem_setOf_eq, map_inv] at hu ⊢
    exact hu.units_inv_left

theorem mem_gaugeStab (Y : Yukawa) (u : UAF) :
    u ∈ GaugeStab Y ↔ (AdH u : Module.End ℝ HFGen) * diracY Y = diracY Y * (AdH u : Module.End ℝ HFGen) :=
  Iff.rfl

/-! ## A2. `q = ι(λ)` is sufficient, for every `Y` -/

section Units
variable (d : Fin 4 → ℂ) (Z : HFBlock)

theorem diag_e02 : diagonal d * (e02 * Z) = d 0 • (e02 * Z) := by
  rw [← mul_assoc, show diagonal d * e02 = d 0 • e02 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e02], Matrix.smul_mul]
theorem e02_diag : e02 * (diagonal d * Z) = d 2 • (e02 * Z) := by
  rw [← mul_assoc, show e02 * diagonal d = d 2 • e02 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e02], Matrix.smul_mul]
theorem diag_e20 : diagonal d * (e20 * Z) = d 2 • (e20 * Z) := by
  rw [← mul_assoc, show diagonal d * e20 = d 2 • e20 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e20], Matrix.smul_mul]
theorem e20_diag : e20 * (diagonal d * Z) = d 0 • (e20 * Z) := by
  rw [← mul_assoc, show e20 * diagonal d = d 0 • e20 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e20], Matrix.smul_mul]
theorem diag_e13 : diagonal d * (e13 * Z) = d 1 • (e13 * Z) := by
  rw [← mul_assoc, show diagonal d * e13 = d 1 • e13 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e13], Matrix.smul_mul]
theorem e13_diag : e13 * (diagonal d * Z) = d 3 • (e13 * Z) := by
  rw [← mul_assoc, show e13 * diagonal d = d 3 • e13 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e13], Matrix.smul_mul]
theorem diag_e31 : diagonal d * (e31 * Z) = d 3 • (e31 * Z) := by
  rw [← mul_assoc, show diagonal d * e31 = d 3 • e31 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e31], Matrix.smul_mul]
theorem e31_diag : e31 * (diagonal d * Z) = d 1 • (e31 * Z) := by
  rw [← mul_assoc, show e31 * diagonal d = d 1 • e31 by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e31], Matrix.smul_mul]
theorem e20_mul_diag' : e20 * diagonal d = d 0 • e20 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e20]
theorem diag_mul_e20' : diagonal d * e20 = d 2 • e20 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e20]
theorem e02_mul_diag' : e02 * diagonal d = d 2 • e02 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e02]
theorem diag_mul_e02' : diagonal d * e02 = d 0 • e02 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e02]
theorem e31_mul_diag' : e31 * diagonal d = d 1 • e31 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e31]
theorem diag_mul_e31' : diagonal d * e31 = d 3 • e31 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e31]
theorem e13_mul_diag' : e13 * diagonal d = d 3 • e13 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e13]
theorem diag_mul_e13' : diagonal d * e13 = d 1 • e13 := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [e13]

end Units

theorem e20_mul_colourMat' (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) : e20 * colourMat l m = l • e20 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem e20_mul_colourMat_mul' (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) :
    e20 * (colourMat l m * Z) = l • (e20 * Z) := by
  rw [← mul_assoc, e20_mul_colourMat', Matrix.smul_mul]
theorem colourMat_mul_e02' (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) : colourMat l m * e02 = l • e02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem colourMat_mul_e02_mul' (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) :
    colourMat l m * (e02 * Z) = l • (e02 * Z) := by
  rw [← mul_assoc, colourMat_mul_e02', Matrix.smul_mul]

theorem weakMat_iotaC (l : ℂ) : weakMat l (quatM2 (iotaC l)) = diagonal ![l, star l, l, star l] := by
  rw [quatM2_iotaC]; ext i j; fin_cases i <;> fin_cases j <;> simp [weakMat]

theorem ePc_mul_colourMat_mul' (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) :
    ePc * (colourMat l m * Z) = colourMat l m * (ePc * Z) := by
  rw [← mul_assoc, ePc_mul_colourMat, mul_assoc]

/-- The gauge action of `(λ, ι(λ), m)`, written out. -/
theorem AdH_iotaC_apply (u : UAF) (hq : (u : AFinite).2.1 = iotaC (u : AFinite).1) (p : HFGen) :
    (AdH u : Module.End ℝ HFGen) p =
      (diagonal ![(u : AFinite).1, star (u : AFinite).1, (u : AFinite).1, star (u : AFinite).1] *
          (p.1 * colourMat (star (u : AFinite).1) (star (u : AFinite).2.2)),
        colourMat (u : AFinite).1 (u : AFinite).2.2 *
          (p.2 * diagonal ![star (u : AFinite).1, (u : AFinite).1, star (u : AFinite).1, (u : AFinite).1])) := by
  rw [AdH_apply]
  have h1 : piWeak (u : AFinite) = diagonal ![(u : AFinite).1, star (u : AFinite).1, (u : AFinite).1,
      star (u : AFinite).1] := by rw [piWeak_apply, hq, weakMat_iotaC]
  have h2 : piWeak (star (u : AFinite)) = diagonal ![star (u : AFinite).1, (u : AFinite).1, star (u : AFinite).1,
      (u : AFinite).1] := by
    rw [piWeak_apply, Prod.snd_star, Prod.fst_star, Prod.fst_star, hq, star_iotaC, weakMat_iotaC, star_star]
  simp only [bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, h1, h2,
    piColour_apply, Prod.fst_star, Prod.snd_star]

/-- ★ **P10 (⇐), for every `Y`.** `q = ι(λ)` puts `u` in `GaugeStab Y`. -/
theorem mem_gaugeStab_of (Y : Yukawa) (u : UAF) (hq : (u : AFinite).2.1 = iotaC (u : AFinite).1) :
    u ∈ GaugeStab Y := by
  rw [mem_gaugeStab]
  refine LinearMap.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  simp only [Module.End.mul_apply, AdH_iotaC_apply u hq]
  refine Prod.ext ?_ ?_ <;>
    simp only [diracY_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      diag_e02, e02_diag, diag_e20, e20_diag, diag_e13, e13_diag, diag_e31, e31_diag, e20_mul_diag', diag_mul_e20',
      e02_mul_diag', diag_mul_e02', e31_mul_diag', diag_mul_e31', e13_mul_diag', diag_mul_e13', e00_mul_colourMat,
      ePc_mul_colourMat, e20_mul_colourMat', e20_mul_colourMat_mul', colourMat_mul_e02', colourMat_mul_e02_mul',
      e00_mul_colourMat_mul, ePc_mul_colourMat_mul', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, smul_smul, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one] <;>
    module

/-! ## A3. `q = ι(λ)` is necessary once a Dirac coupling is nonzero -/

theorem iotaC_one : iotaC 1 = 1 := by ext <;> simp [iotaC] <;> rfl

theorem iotaC_mul (z w : ℂ) : iotaC (z * w) = iotaC z * iotaC w := by
  ext <;> simp [iotaC, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem normSq_iotaC (z : ℂ) : Quaternion.normSq (iotaC z) = Complex.normSq z := by
  rw [Quaternion.normSq_def', Complex.normSq_apply]; simp [iotaC]; ring

/-- The colour element `(1, 1, g)` of `U(A_F)`. -/
noncomputable def colourU (g : Matrix (Fin 3) (Fin 3) ℂ) (hg : star g * g = 1 ∧ g * star g = 1) : UAF :=
  ⟨(1, 1, g), by
    rw [Unitary.mem_iff]
    exact ⟨Prod.ext (by simp) (Prod.ext (by simp) hg.1), Prod.ext (by simp) (Prod.ext (by simp) hg.2)⟩⟩

theorem colourU_mem (Y : Yukawa) (g) (hg) : colourU g hg ∈ GaugeStab Y :=
  mem_gaugeStab_of Y _ (by simp [colourU, iotaC_one])

/-- Entry of `Ad(v)` on a particle matrix unit. -/
theorem AdH_single_fst (v : UAF) (c : ℂ) (i j a b : Fin 4) :
    ((AdH v : Module.End ℝ HFGen) (c • (single i j 1 : HFBlock), 0)).1 a b =
      c * (piWeak (v : AFinite) a i * piColour (star (v : AFinite)) j b) := by
  rw [AdH_apply]
  simp only [bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [conj_single_apply]

/-- ★ **P10.** With a nonzero Dirac coupling, `u ∈ GaugeStab Y ↔ q = ι(λ)`. -/
theorem mem_gaugeStab_iff {Y : Yukawa} (hY : HasDirac Y) (u : UAF) :
    u ∈ GaugeStab Y ↔ (u : AFinite).2.1 = iotaC (u : AFinite).1 := by
  refine ⟨fun hu => ?_, mem_gaugeStab_of Y u⟩
  obtain ⟨hl, -, -⟩ := unitary_parts u
  have hm := Unitary.star_mul_self_of_mem u.2
  have hm' := Unitary.mul_star_self_of_mem u.2
  set m := (u : AFinite).2.2
  have hg : star (star m) * star m = 1 ∧ star m * star (star m) = 1 := by
    rw [star_star]; exact ⟨congrArg (fun z => z.2.2) hm', congrArg (fun z => z.2.2) hm⟩
  -- reduce to trivial colour part
  set v := u * colourU (star m) hg
  have hv : v ∈ GaugeStab Y := (GaugeStab Y).mul_mem hu (colourU_mem Y _ hg)
  have hvl : (v : AFinite).1 = (u : AFinite).1 := by simp [v, colourU]
  have hvq : (v : AFinite).2.1 = (u : AFinite).2.1 := by simp [v, colourU]
  have hvm : (v : AFinite).2.2 = 1 := by
    simp only [v, colourU, Submonoid.coe_mul, Prod.snd_mul]; exact congrArg (fun z => z.2.2) hm'
  rw [mem_gaugeStab] at hv
  set l := (u : AFinite).1
  set q := (u : AFinite).2.1
  have hW : ∀ a b, piWeak (v : AFinite) a b = weakMat l (quatM2 q) a b := by
    intro a b; rw [piWeak_apply, hvl, hvq]
  have hC : ∀ a b, piColour (star (v : AFinite)) a b = colourMat (star l) 1 a b := by
    intro a b; rw [piColour_apply, Prod.fst_star, Prod.snd_star, Prod.snd_star, hvl, hvm, star_one]
  have hsl : star l ≠ 0 := by
    intro h; rw [h, zero_mul] at hl; exact zero_ne_one hl
  have hl0 : l ≠ 0 := by
    intro h; rw [h, mul_zero] at hl; exact zero_ne_one hl
  -- the entries of `quatM2 q` forced by one coupling
  have key : (quatM2 q 1 0 = 0 ∧ quatM2 q 0 0 = l) ∨ (quatM2 q 0 1 = 0 ∧ quatM2 q 1 1 = star l) := by
    rcases hY with hν | he | hu' | hd
    · left
      have k := LinearMap.congr_fun hv vNuR
      simp only [Module.End.mul_apply, diracY_vNuR] at k
      have a := congrArg (fun p : HFGen => p.1 1 0) k
      have b := congrArg (fun p : HFGen => p.1 0 0) k
      have e := diracY_fst_entries Y ((AdH v : Module.End ℝ HFGen) vNuR)
      simp only [e.1, e.2.1] at a b
      have hv1 : (Y.nu • wNuL + star Y.R • wNuRbar) = (Y.nu • (single 0 0 1 : HFBlock), 0) + (0, star Y.R • single 0 2 1) := by
        simp [wNuL, wNuRbar]
      have hsplit : ∀ a' b', ((AdH v : Module.End ℝ HFGen) (Y.nu • wNuL + star Y.R • wNuRbar)).1 a' b' =
          Y.nu * (piWeak (v : AFinite) a' 0 * piColour (star (v : AFinite)) 0 b') := by
        intro a' b'
        rw [hv1, map_add, Prod.fst_add, Matrix.add_apply, AdH_single_fst]
        simp [AdH_apply, bimodLCCM, bimodRCCM, L, R_op]
      have hvv : ∀ a' b', ((AdH v : Module.End ℝ HFGen) vNuR).1 a' b' =
          piWeak (v : AFinite) a' 2 * piColour (star (v : AFinite)) 0 b' := by
        intro a' b'; have := AdH_single_fst v 1 2 0 a' b'; simpa [vNuR] using this
      rw [hsplit, hvv] at a b
      simp only [hW, hC] at a b
      simp [weakMat, colourMat] at a b
      exact ⟨by tauto, by tauto⟩
    · right
      have k := LinearMap.congr_fun hv vER
      simp only [Module.End.mul_apply, diracY_vER] at k
      have a := congrArg (fun p : HFGen => p.1 0 0) k
      have b := congrArg (fun p : HFGen => p.1 1 0) k
      have e := diracY_fst_entries Y ((AdH v : Module.End ℝ HFGen) vER)
      simp only [e.1, e.2.1] at a b
      have hsplit : ∀ a' b', ((AdH v : Module.End ℝ HFGen) (Y.e • wEL)).1 a' b' =
          Y.e * (piWeak (v : AFinite) a' 1 * piColour (star (v : AFinite)) 0 b') := by
        intro a' b'; have := AdH_single_fst v Y.e 1 0 a' b'; simpa [wEL] using this
      have hvv : ∀ a' b', ((AdH v : Module.End ℝ HFGen) vER).1 a' b' =
          piWeak (v : AFinite) a' 3 * piColour (star (v : AFinite)) 0 b' := by
        intro a' b'; have := AdH_single_fst v 1 3 0 a' b'; simpa [vER] using this
      rw [hsplit, hvv] at a b
      simp only [hW, hC] at a b
      simp [weakMat, colourMat] at a b
      have b' : quatM2 q 1 1 = (starRingEnd ℂ) l := by tauto
      exact ⟨by tauto, b'⟩
    · left
      have k := LinearMap.congr_fun hv vUR
      simp only [Module.End.mul_apply, diracY_vUR] at k
      have a := congrArg (fun p : HFGen => p.1 1 1) k
      have b := congrArg (fun p : HFGen => p.1 0 1) k
      have e := diracY_fst_entries Y ((AdH v : Module.End ℝ HFGen) vUR)
      simp only [e.2.2.1, e.2.2.2] at a b
      have hsplit : ∀ a' b', ((AdH v : Module.End ℝ HFGen) (Y.u • wUL)).1 a' b' =
          Y.u * (piWeak (v : AFinite) a' 0 * piColour (star (v : AFinite)) 1 b') := by
        intro a' b'; have := AdH_single_fst v Y.u 0 1 a' b'; simpa [wUL] using this
      have hvv : ∀ a' b', ((AdH v : Module.End ℝ HFGen) vUR).1 a' b' =
          piWeak (v : AFinite) a' 2 * piColour (star (v : AFinite)) 1 b' := by
        intro a' b'; have := AdH_single_fst v 1 2 1 a' b'; simpa [vUR] using this
      rw [hsplit, hvv] at a b
      simp only [hW, hC] at a b
      simp [weakMat, colourMat] at a b
      exact ⟨by tauto, by tauto⟩
    · right
      have k := LinearMap.congr_fun hv vDR
      simp only [Module.End.mul_apply, diracY_vDR] at k
      have a := congrArg (fun p : HFGen => p.1 0 1) k
      have b := congrArg (fun p : HFGen => p.1 1 1) k
      have e := diracY_fst_entries Y ((AdH v : Module.End ℝ HFGen) vDR)
      simp only [e.2.2.1, e.2.2.2] at a b
      have hsplit : ∀ a' b', ((AdH v : Module.End ℝ HFGen) (Y.d • wDL)).1 a' b' =
          Y.d * (piWeak (v : AFinite) a' 1 * piColour (star (v : AFinite)) 1 b') := by
        intro a' b'; have := AdH_single_fst v Y.d 1 1 a' b'; simpa [wDL] using this
      have hvv : ∀ a' b', ((AdH v : Module.End ℝ HFGen) vDR).1 a' b' =
          piWeak (v : AFinite) a' 3 * piColour (star (v : AFinite)) 1 b' := by
        intro a' b'; have := AdH_single_fst v 1 3 1 a' b'; simpa [vDR] using this
      rw [hsplit, hvv] at a b
      simp only [hW, hC] at a b
      simp [weakMat, colourMat] at a b
      have b' : quatM2 q 1 1 = (starRingEnd ℂ) l := by tauto
      exact ⟨by tauto, b'⟩
  -- read `q` off its matrix
  obtain ⟨e00, e10, e01, e11⟩ := quatM2_entries q
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · rw [e10] at k1; rw [e00] at k2
    have a1 := congrArg Complex.re k1; have a2 := congrArg Complex.im k1
    have b1 := congrArg Complex.re k2; have b2 := congrArg Complex.im k2
    simp at a1 a2 b1 b2
    ext <;> simp [iotaC] <;> linarith
  · rw [e01] at k1; rw [e11] at k2
    have a1 := congrArg Complex.re k1; have a2 := congrArg Complex.im k1
    have b1 := congrArg Complex.re k2; have b2 := congrArg Complex.im k2
    simp at a1 a2 b1 b2
    ext <;> simp [iotaC] <;> linarith

/-! ## A4. The Majorana term alone breaks nothing -/

theorem unit_l (u : UAF) : (u : AFinite).1 * (starRingEnd ℂ) (u : AFinite).1 = 1 := by
  obtain ⟨hl, -, -⟩ := unitary_parts u; rw [mul_comm]; exact hl

theorem AdH_smul (u : UAF) (c : ℂ) (p : HFGen) :
    (AdH u : Module.End ℝ HFGen) (c • p) = c • (AdH u : Module.End ℝ HFGen) p := by
  rw [AdH_apply, AdH_apply, bimodR_smul, bimodL_smul]

theorem AdH_fixes_vNuR (u : UAF) : (AdH u : Module.End ℝ HFGen) vNuR = vNuR := by
  have hl := unit_l u
  refine Prod.ext ?_ ?_
  · ext a b
    have := AdH_single_fst u 1 2 0 a b
    simp only [one_smul, one_mul] at this
    rw [show vNuR = ((1 : ℂ) • (single 2 0 1 : HFBlock), (0 : HFBlock)) by simp [vNuR]]
    rw [show ((1 : ℂ) • (single 2 0 1 : HFBlock)) = single 2 0 1 by simp, this]
    simp only [vNuR, piWeak_apply, piColour_apply, Prod.fst_star, Prod.snd_star]
    fin_cases a <;> fin_cases b <;> simp [weakMat, colourMat, single_apply, hl]
  · simp [AdH_apply, vNuR, bimodLCCM, bimodRCCM, L, R_op]

theorem AdH_fixes_wNuRbar (u : UAF) : (AdH u : Module.End ℝ HFGen) wNuRbar = wNuRbar := by
  have hl := unit_l u
  refine Prod.ext ?_ ?_
  · simp [AdH_apply, wNuRbar, bimodLCCM, bimodRCCM, L, R_op]
  · ext a b
    simp only [AdH_apply, wNuRbar, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    rw [conj_single_apply]
    simp only [piWeak_apply, piColour_apply, Prod.fst_star, Prod.snd_star]
    fin_cases a <;> fin_cases b <;> simp [weakMat, colourMat, single_apply, hl]

theorem AdH_fst_20 (u : UAF) (p : HFGen) : ((AdH u : Module.End ℝ HFGen) p).1 2 0 = p.1 2 0 := by
  have hl := unit_l u
  simp only [AdH_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, piWeak_apply, piColour_apply, Prod.fst_star, Prod.snd_star]
  simp [Matrix.mul_apply, Fin.sum_univ_four, weakMat, colourMat]
  linear_combination p.1 2 0 * hl

theorem AdH_snd_02 (u : UAF) (p : HFGen) : ((AdH u : Module.End ℝ HFGen) p).2 0 2 = p.2 0 2 := by
  have hl := unit_l u
  simp only [AdH_apply, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, piWeak_apply, piColour_apply, Prod.fst_star, Prod.snd_star]
  simp [Matrix.mul_apply, Fin.sum_univ_four, weakMat, colourMat]
  linear_combination p.2 0 2 * hl

/-- ★ **P11 (G-W6).** With the Majorana term alone, every gauge transformation commutes with `D`. -/
theorem gaugeStab_majorana (R : ℂ) : GaugeStab ⟨0, 0, 0, 0, R⟩ = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_gaugeStab]
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply, diracY_majorana_apply, map_add, AdH_smul, AdH_fixes_vNuR, AdH_fixes_wNuRbar,
    AdH_fst_20, AdH_snd_02]

/-! ## A5. `GaugeStab Y ≅ U(1) × U(3)` -/

theorem norm_l (u : UAF) : ‖(u : AFinite).1‖ = 1 := by
  obtain ⟨hl, -, -⟩ := unitary_parts u
  have h2 : ‖(u : AFinite).1‖ ^ 2 = 1 := by
    rw [Complex.star_def, Complex.conj_mul'] at hl; exact_mod_cast hl
  nlinarith [norm_nonneg (u : AFinite).1]

/-- A complex number of modulus one, as a point of the circle. -/
def circOf (z : ℂ) (h : ‖z‖ = 1) : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩

@[simp] theorem circOf_coe (z : ℂ) (h : ‖z‖ = 1) : ((circOf z h : Circle) : ℂ) = z := rfl

theorem m_mem_unitary (u : UAF) : (u : AFinite).2.2 ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
  Unitary.mem_iff.mpr ⟨congrArg (fun z => z.2.2) (Unitary.star_mul_self_of_mem u.2),
    congrArg (fun z => z.2.2) (Unitary.mul_star_self_of_mem u.2)⟩

/-- `u ↦ (λ, m)` on `GaugeStab Y`. -/
noncomputable def gaugeStabHom (Y : Yukawa) : GaugeStab Y →* Circle × Matrix.unitaryGroup (Fin 3) ℂ where
  toFun u := (circOf _ (norm_l u), ⟨_, m_mem_unitary u⟩)
  map_one' := by ext <;> simp
  map_mul' u v := by
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_) <;> simp

theorem iotaC_mem_unitary {w : ℂ} (hw : ‖w‖ = 1) : iotaC w ∈ unitary (Quaternion ℝ) := by
  have h : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.star_mul_self, normSq_iotaC, h]; simp
  · rw [Quaternion.self_mul_star, normSq_iotaC, h]; simp

/-- The unitary `(w, ι(w), g)`. -/
noncomputable def stabElem (w : Circle) (g : Matrix.unitaryGroup (Fin 3) ℂ) : UAF :=
  ⟨((w : ℂ), iotaC w, (g : Matrix (Fin 3) (Fin 3) ℂ)), by
    have hw := circle_star_mul w
    have hw' : (w : ℂ) * star (w : ℂ) = 1 := by rw [mul_comm]; exact hw
    have hq := iotaC_mem_unitary (Circle.norm_coe w)
    rw [Unitary.mem_iff]
    exact ⟨Prod.ext hw (Prod.ext (Unitary.star_mul_self_of_mem hq) (Unitary.star_mul_self_of_mem g.2)),
      Prod.ext hw' (Prod.ext (Unitary.mul_star_self_of_mem hq) (Unitary.mul_star_self_of_mem g.2))⟩⟩

/-- ★ **P12.** With a nonzero Dirac coupling, `GaugeStab Y ≃* U(1) × U(3)`, `u ↦ (λ, m)`: CCM Rem 2.19's
`C_F = {(λ, λ, 0)}` at group level. -/
noncomputable def gaugeStabEquiv {Y : Yukawa} (hY : HasDirac Y) :
    GaugeStab Y ≃* Circle × Matrix.unitaryGroup (Fin 3) ℂ :=
  MulEquiv.ofBijective (gaugeStabHom Y) ⟨by
    rintro ⟨⟨u, hu⟩, hus⟩ ⟨⟨v, hv⟩, hvs⟩ h
    have h1 : u.1 = v.1 := by simpa [gaugeStabHom] using congrArg (fun z => ((z.1 : Circle) : ℂ)) h
    have h3 : u.2.2 = v.2.2 := by
      simpa [gaugeStabHom] using
        congrArg (fun z : Circle × Matrix.unitaryGroup (Fin 3) ℂ => (z.2 : Matrix (Fin 3) (Fin 3) ℂ)) h
    have hq1 := (mem_gaugeStab_iff hY ⟨u, hu⟩).1 hus
    have hq2 := (mem_gaugeStab_iff hY ⟨v, hv⟩).1 hvs
    simp only at hq1 hq2
    apply Subtype.ext; apply Subtype.ext
    exact Prod.ext h1 (Prod.ext (by rw [hq1, hq2, h1]) h3),
  by
    rintro ⟨w, g⟩
    refine ⟨⟨stabElem w g, mem_gaugeStab_of Y _ rfl⟩, ?_⟩
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_) <;> rfl⟩

theorem gaugeStab_inf_SUAF {Y : Yukawa} (hY : HasDirac Y) (u : UAF) :
    u ∈ GaugeStab Y ⊓ SUAF ↔ (u : AFinite).2.1 = iotaC (u : AFinite).1 ∧
      ((u : AFinite).1 * (u : AFinite).2.2.det) ^ 4 = 1 := by
  rw [Subgroup.mem_inf, mem_gaugeStab_iff hY, mem_SUAF_iff, Units.ext_iff]
  simp

/-! ## A6. Photon × colour: `ψ(w, g) = φ(w, ι(w³), g)` -/

/-- `ι` on the circle, as a homomorphism to the unit quaternions. -/
noncomputable def iotaU : Circle →* unitary (Quaternion ℝ) where
  toFun w := ⟨iotaC w, iotaC_mem_unitary (Circle.norm_coe w)⟩
  map_one' := Subtype.ext (by simp [iotaC_one])
  map_mul' w v := Subtype.ext (by simp [iotaC_mul])

/-- `(w, g) ↦ (w, ι(w³), g)`. -/
noncomputable def embPsi : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ →* SMGroup :=
  (MonoidHom.fst _ _).prod ((iotaU.comp ((powMonoidHom 3).comp (MonoidHom.fst _ _))).prod (MonoidHom.snd _ _))

/-- **`ψ`**: photon × colour inside `U(1) × SU(2) × SU(3)`. -/
noncomputable def psi : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ →* UAF := phi.comp embPsi

@[simp] theorem embPsi_apply (x : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    embPsi x = (x.1, iotaU (x.1 ^ 3), x.2) := rfl

theorem psi_coe (x : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    ((psi x : UAF) : AFinite) =
      ((x.1 : ℂ) ^ 3, iotaC ((x.1 : ℂ) ^ 3), star (x.1 : ℂ) • (x.2 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  simp [psi, phiVal, iotaU, Circle.coe_pow]

/-- ★ **P13(a).** `range ψ = GaugeStab Y ⊓ range φ`. -/
theorem range_psi {Y : Yukawa} (hY : HasDirac Y) : psi.range = GaugeStab Y ⊓ phi.range := by
  ext u
  rw [Subgroup.mem_inf, MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨mem_gaugeStab_of Y _ (by rw [psi_coe]), embPsi x, rfl⟩
  · rintro ⟨hs, x, rfl⟩
    have hq := (mem_gaugeStab_iff hY _).1 hs
    rw [phi_coe] at hq
    simp only [phiVal] at hq
    refine ⟨(x.1, x.2.2), ?_⟩
    apply congrArg phi
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    simp [iotaU, hq, Circle.coe_pow]

theorem mem_ker_psi (x : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    x ∈ psi.ker ↔ (x.1 : ℂ) ^ 3 = 1 ∧ (x.2 : Matrix (Fin 3) (Fin 3) ℂ) = (x.1 : ℂ) • 1 := by
  rw [psi, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, mem_ker_phi]
  simp only [embPsi_apply]
  constructor
  · rintro ⟨-, h3, hg⟩; exact ⟨h3, hg⟩
  · rintro ⟨h3, hg⟩
    refine ⟨?_, h3, hg⟩
    simp [iotaU, Circle.coe_pow, h3, iotaC_one]

/-- ★ **P13(b).** `ker ψ ≅ μ₃`. -/
noncomputable def kerPsiEquiv : psi.ker ≃* rootsOfUnity 3 ℂ :=
  MulEquiv.ofBijective
    ((Circle.toUnits.comp ((MonoidHom.fst _ _).comp psi.ker.subtype)).codRestrict (rootsOfUnity 3 ℂ)
      (fun x => (mem_rootsOfUnity' 3 _).2 (by simpa using ((mem_ker_psi x.1).1 x.2).1)))
    ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : (x.1 : ℂ) = (y.1 : ℂ) := by
        have := congrArg (fun z : rootsOfUnity 3 ℂ => ((z : ℂˣ) : ℂ)) hxy
        simpa using this
      have hx3 := ((mem_ker_psi x).1 hx).2
      have hy3 := ((mem_ker_psi y).1 hy).2
      apply Subtype.ext
      exact Prod.ext (Circle.ext hxy') (Subtype.ext (by rw [hx3, hy3, hxy'])),
    by
      rintro ⟨ζ, hζ⟩
      have h3 : (ζ : ℂ) ^ 3 = 1 := (mem_rootsOfUnity' 3 ζ).1 hζ
      have hn : ‖(ζ : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h3 (by norm_num)
      refine ⟨⟨(circOf _ hn, ⟨(ζ : ℂ) • 1, smul_one_mem_su3 h3⟩), (mem_ker_psi _).2 ⟨h3, rfl⟩⟩, ?_⟩
      apply Subtype.ext; apply Units.ext
      simp⟩

theorem mem_ker_AdH_psi (x : Circle × Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    x ∈ (AdH.comp psi).ker ↔ (x.1 : ℂ) ^ 6 = 1 ∧ (x.2 : Matrix (Fin 3) (Fin 3) ℂ) = ((x.1 : ℂ) ^ 4) • 1 := by
  rw [psi, ← MonoidHom.comp_assoc, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, mem_ker_AdH_phi]
  simp only [embPsi_apply]
  constructor
  · rintro ⟨h6, -, hg⟩; exact ⟨h6, hg⟩
  · rintro ⟨h6, hg⟩
    refine ⟨h6, ?_, hg⟩
    have h3 : (x.1 : ℂ) ^ 3 = 1 ∨ (x.1 : ℂ) ^ 3 = -1 := by
      apply mul_self_eq_one_iff.mp; rw [← pow_add]; exact h6
    simp only [iotaU, MonoidHom.coe_mk, OneHom.coe_mk, Circle.coe_pow]
    rcases h3 with h | h <;> rw [h] <;> ext <;> simp [iotaC] <;> rfl

/-- ★ **P13(c).** `ker(Ad ∘ ψ) ≅ μ₆ ≅ ℤ/6`. -/
noncomputable def kerAdPsiEquiv : (AdH.comp psi).ker ≃* rootsOfUnity 6 ℂ :=
  MulEquiv.ofBijective
    ((Circle.toUnits.comp ((MonoidHom.fst _ _).comp (AdH.comp psi).ker.subtype)).codRestrict (rootsOfUnity 6 ℂ)
      (fun x => (mem_rootsOfUnity' 6 _).2 (by simpa using ((mem_ker_AdH_psi x.1).1 x.2).1)))
    ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : (x.1 : ℂ) = (y.1 : ℂ) := by
        have := congrArg (fun z : rootsOfUnity 6 ℂ => ((z : ℂˣ) : ℂ)) hxy
        simpa using this
      have hx3 := ((mem_ker_AdH_psi x).1 hx).2
      have hy3 := ((mem_ker_AdH_psi y).1 hy).2
      apply Subtype.ext
      exact Prod.ext (Circle.ext hxy') (Subtype.ext (by rw [hx3, hy3, hxy'])),
    by
      rintro ⟨ζ, hζ⟩
      have h6 : (ζ : ℂ) ^ 6 = 1 := (mem_rootsOfUnity' 6 ζ).1 hζ
      have hn : ‖(ζ : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h6 (by norm_num)
      have h12 : ((ζ : ℂ) ^ 4) ^ 3 = 1 := by
        rw [← pow_mul, show 4 * 3 = 6 * 2 by rfl, pow_mul, h6, one_pow]
      refine ⟨⟨(circOf _ hn, ⟨((ζ : ℂ) ^ 4) • 1, smul_one_mem_su3 h12⟩), (mem_ker_AdH_psi _).2 ⟨h6, rfl⟩⟩, ?_⟩
      apply Subtype.ext; apply Units.ext
      simp⟩

/-- ★ **P13(c).** `ker(Ad ∘ φ)` lies in `ψ`'s image of `U(1) × SU(3)`: its `SU(2)` coordinate is `ι(w³)`. -/
theorem ker_AdH_phi_le : ∀ x ∈ (AdH.comp phi).ker, (x.2.1 : Quaternion ℝ) = iotaC ((x.1 : ℂ) ^ 3) := by
  intro x hx
  obtain ⟨h6, hq, -⟩ := (mem_ker_AdH_phi x).1 hx
  have h3 : (x.1 : ℂ) ^ 3 = 1 ∨ (x.1 : ℂ) ^ 3 = -1 := by
    apply mul_self_eq_one_iff.mp; rw [← pow_add]; exact h6
  rw [hq]
  rcases h3 with h | h <;> rw [h] <;> ext <;> simp [iotaC] <;> rfl

/-! ## A7. The photon at group level -/

/-- `6Q` on particle entry `(i, j)`. -/
def qExp (i j : Fin 4) : ℤ := if i.val % 2 = 0 then (if j = 0 then 0 else 4) else (if j = 0 then -6 else -2)

theorem qExp_eq (i j : Fin 4) : (qExp i j : ℝ) = 6 * elCharge i j := by
  fin_cases i <;> fin_cases j <;> simp [qExp, elCharge] <;> norm_num

theorem psi_W (w : Circle) :
    piWeak ((psi (w, 1) : UAF) : AFinite) = diagonal ![(w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3, (w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3] := by
  rw [piWeak_apply, psi_coe]
  simp only
  rw [weakMat_iotaC, star_pow, circle_star_eq_inv]

theorem psi_C (w : Circle) :
    piColour (star ((psi (w, 1) : UAF) : AFinite)) =
      diagonal ![((w : ℂ)⁻¹) ^ 3, (w : ℂ), (w : ℂ), (w : ℂ)] := by
  have hs := circle_star_eq_inv w
  rw [psi_coe]
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, hs, Prod.star_def, Matrix.one_apply]

theorem psi_exp (w : Circle) (i j : Fin 4) :
    ![(w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3, (w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3] i * ![((w : ℂ)⁻¹) ^ 3, (w : ℂ), (w : ℂ), (w : ℂ)] j =
      (w : ℂ) ^ qExp i j := by
  have h0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  fin_cases i <;> fin_cases j <;> simp [qExp, _root_.zpow_neg, inv_pow] <;> field_simp <;> ring

/-- ★ **P14.** `Ad(ψ(w, 1))` scales particle entry `(i, j)` by `w^{6Q}`. -/
theorem AdH_psi_entry (w : Circle) (i j : Fin 4) :
    (AdH (psi (w, 1)) : Module.End ℝ HFGen) (entry i j) = ((w : ℂ) ^ qExp i j) • entry i j := by
  rw [AdH_apply]
  refine Prod.ext ?_ ?_
  · simp only [entry, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Prod.smul_fst]
    rw [psi_W, psi_C]
    ext a b
    rw [conj_single_apply, Matrix.smul_apply, single_apply, ← psi_exp w i j]
    simp only [diagonal_apply, smul_eq_mul]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]
  · simp [entry, bimodLCCM, bimodRCCM, L, R_op]

/-! ## A8. Witnesses -/

/-- `[VW]` **G-W7.** The hypercharge element `φ(w, 1, 1)` with `w³ ∉ ℝ` is broken. -/
theorem hypercharge_not_gaugeStab {Y : Yukawa} (hY : HasDirac Y) (w : Circle) (hw : ((w : ℂ) ^ 3).im ≠ 0) :
    phi (w, 1, 1) ∉ GaugeStab Y := by
  rw [mem_gaugeStab_iff hY, phi_coe]
  intro h
  have := congrArg (fun z : Quaternion ℝ => z.imI) h
  simp [phiVal, iotaC] at this
  exact hw this.symm

theorem jQuat_mem_unitary : jQuat ∈ unitary (Quaternion ℝ) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩
  · rw [Quaternion.star_mul_self]; ext <;> simp [jQuat, Quaternion.normSq_def'] <;> rfl
  · rw [Quaternion.self_mul_star]; ext <;> simp [jQuat, Quaternion.normSq_def'] <;> rfl

/-- `[VW]` **G-W7.** The `SU(2)` element `φ(1, j, 1)` is broken. -/
theorem su2j_not_gaugeStab {Y : Yukawa} (hY : HasDirac Y) : phi (1, ⟨jQuat, jQuat_mem_unitary⟩, 1) ∉ GaugeStab Y := by
  rw [mem_gaugeStab_iff hY, phi_coe]
  intro h
  have := congrArg (fun z : Quaternion ℝ => z.imJ) h
  simp [phiVal, iotaC, jQuat] at this

/-- The colour rotation `[[0,1,0],[−1,0,0],[0,0,1]] ∈ SU(3)`. -/
noncomputable def gRot : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; -1, 0, 0; 0, 0, 1]

theorem gRot_mem : gRot ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [gRot, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply]
  · simp [gRot, Matrix.det_fin_three]

/-- `[VW]` **G-W8 (i).** `Ad(ψ(1, g))` with `g` not diagonal stabilises every `D(Y)` but is not a triple symmetry: it
does not commute with `π°(0, 0, E₁₁)`. -/
theorem gaugeStab_not_tripleSym :
    ∃ g, ∀ Y, psi (1, g) ∈ GaugeStab Y ∧ ¬ IsTripleSym (AdH (psi (1, g)) : Module.End ℝ HFGen) := by
  refine ⟨⟨gRot, gRot_mem⟩, fun Y => ⟨mem_gaugeStab_of Y _ (by rw [psi_coe]), fun hS => ?_⟩⟩
  have h := LinearMap.congr_fun (hS.commR (0, 0, single 0 0 1)) (single 0 1 1, 0)
  have e := congrArg (fun p : HFGen => p.1 0 2) h
  simp [Module.End.mul_apply, AdH_apply, psi_coe, bimodLCCM, bimodRCCM, L, R_op, weakMat, colourMat, gRot,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, single_apply, Matrix.star_apply, iotaC_one] at e

/-- The lepton sign. -/
noncomputable def leptonSign : Fin 6 → ℂ := ![-1, 1, -1, -1, 1, 1]

/-- `[VW]` **G-W8 (ii).** The lepton sign fixes every `D(Y)` and is not a gauge transformation: every `Ad(u)` fixes
`ν_R`, while the lepton sign negates it. -/
theorem leptonSign_not_Ad :
    (∀ Y, rotY leptonSign Y = Y) ∧ ∀ u : UAF, (AdH u : Module.End ℝ HFGen) ≠ nodePhase leptonSign := by
  refine ⟨fun Y => ?_, fun u h => ?_⟩
  · simp [rotY, leptonSign]
  · have h1 := LinearMap.congr_fun h vNuR
    rw [AdH_fixes_vNuR] at h1
    have e := congrArg (fun p : HFGen => p.1 2 0) h1
    simp [vNuR, phaseMat, node, leptonSign, hadamard_apply] at e
    norm_num at e

end Compatibility.NCG
