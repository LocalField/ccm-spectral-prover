import CCM.NCG.GaugeGroup

/-!
# The gauge action on `H_F` and the `ℤ/6`, one generation

Pre-registration: agent-workspace `Formalization/References/gauge_group_G_preregistration.md`, S4–S6 (P5–P9, G-W3–G-W5).
The predictions are stated verbatim in `GaugeGroup.lean`'s header. This file settles:
* **P5** `mem_ker_AdH`: `Ad(u) = π(u) π°(u*)` has kernel exactly `{1, −1}`.
* **P6** `mem_ker_AdH_phi`, `kerAdPhiEquiv`: `ker(Ad ∘ φ) = {(w, w³, w⁴·1₃) : w⁶ = 1} ≅ ℤ/6`; `SMfaithful`.
* **P7** `AdH_phi_u1_entry`, `AdH_phi_su2`, `AdH_phi_su3`: how each factor acts.
* **P8** `baryonPhase_not_unimodular` (G-W4), **P9** `I11_not_SM` (G-W5), and G-W3 `g_W3`.

**Convention (Baez–Huerta, arXiv:0904.1556).** Their Standard Model group is `(U(1) × SU(2) × SU(3))/ℤ₆` with
`ℤ₆ = {(α, α⁻³, α²)}` and `Q = T₃ + Y`. Here `w` acts on a fermion of hypercharge `Y` (`Q = T₃ + Y/2`) by `w^{3Y}`, and
colour enters through the right action, so particles carry `ḡ`. Our `(w, w³, w⁴·1₃)` is theirs at `α = w` after
`g ↦ ḡ` (`w⁴ = conj(w²)` for `w⁶ = 1`).
-/

namespace Compatibility.NCG

open Matrix

/-! ## S4. `Ad` and its kernel -/

theorem bimodLCCM_mul (a b : AFinite) : bimodLCCM (a * b) = bimodLCCM a * bimodLCCM b := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, Module.End.mul_apply, map_mul,
      Matrix.mul_assoc]

theorem bimodRCCM_mul (a b : AFinite) : bimodRCCM (a * b) = bimodRCCM b * bimodRCCM a := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, Module.End.mul_apply, map_mul,
      Matrix.mul_assoc]

theorem bimodLCCM_one : bimodLCCM 1 = 1 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, map_one, Matrix.one_mul, Module.End.one_apply]

theorem bimodRCCM_one : bimodRCCM 1 = 1 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, map_one, Matrix.mul_one,
      Module.End.one_apply]

/-- Order zero: left and right actions commute. -/
theorem commute_bimodL_bimodR (a b : AFinite) : bimodLCCM a * bimodRCCM b = bimodRCCM b * bimodLCCM a := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> simp [bimodLCCM, bimodRCCM, L, R_op, Matrix.mul_assoc]

/-- `u ↦ π(u) π°(u*)` as a monoid hom into `End_ℝ(H_F)`. -/
noncomputable def AdH0 : UAF →* Module.End ℝ HFGen where
  toFun u := bimodLCCM u * bimodRCCM (star (u : AFinite))
  map_one' := by simp [bimodLCCM_one, bimodRCCM_one]
  map_mul' u v := by
    simp only [Submonoid.coe_mul, StarMul.star_mul, bimodLCCM_mul, bimodRCCM_mul]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, commute_bimodL_bimodR, mul_assoc]

/-- **`Ad`**: the gauge action of `U(A_F)` on `H_F`. -/
noncomputable def AdH : UAF →* (Module.End ℝ HFGen)ˣ := AdH0.toHomUnits

theorem AdH_apply (u : UAF) (p : HFGen) :
    (AdH u : Module.End ℝ HFGen) p = bimodLCCM u (bimodRCCM (star (u : AFinite)) p) := rfl

theorem conj_single_apply {n : Type*} [Fintype n] [DecidableEq n] (W C : Matrix n n ℂ) (i j a b : n) :
    (W * ((single i j (1 : ℂ) : Matrix n n ℂ) * C)) a b = W a i * C j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [single_mul_apply_same, one_mul]
  · intro x _ hx; rw [single_mul_apply_of_ne (c := (1 : ℂ)) i j x b hx C, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Schur's step: `x ↦ W x C` is the identity on `Mₙ(ℂ)` only for `W = c·1`, `C = c⁻¹·1`. -/
theorem scalar_of_conj_id {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (W C : Matrix n n ℂ)
    (h : ∀ x : Matrix n n ℂ, W * (x * C) = x) : ∃ c : ℂ, c ≠ 0 ∧ W = c • 1 ∧ C = c⁻¹ • 1 := by
  have key : ∀ a i j b, W a i * C j b = (single i j (1 : ℂ) : Matrix n n ℂ) a b := fun a i j b => by
    rw [← conj_single_apply]; exact congrFun (congrFun (h _) a) b
  obtain ⟨o⟩ := ‹Nonempty n›
  set c := W o o
  have hc : c * C o o = 1 := by simpa [single_apply] using key o o o o
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc
  have hC : C o o = c⁻¹ := eq_inv_of_mul_eq_one_right hc
  refine ⟨c, hc0, ?_, ?_⟩
  · ext a i
    by_cases hai : a = i
    · subst hai
      have h1 := key a a o o
      simp only [single_apply, and_self, if_true, hC] at h1
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      field_simp at h1
      exact h1
    · have h1 := key a i o o
      simp only [single_apply, Ne.symm hai, false_and, if_false, hC] at h1
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hai, smul_eq_mul, mul_zero]
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact h0
      · exact absurd h0 (inv_ne_zero hc0)
  · ext j b
    by_cases hjb : j = b
    · subst hjb
      have h1 := key o o j j
      simp only [single_apply, and_self, if_true] at h1
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact eq_inv_of_mul_eq_one_right h1
    · have h1 := key o o j b
      simp only [single_apply, hjb, and_false, if_false] at h1
      simp only [Matrix.smul_apply, Matrix.one_apply_ne hjb, smul_eq_mul, mul_zero]
      rcases mul_eq_zero.mp h1 with h0 | h0
      · exact absurd h0 hc0
      · exact h0

theorem AdH_val (u : UAF) : (AdH u : Module.End ℝ HFGen) = bimodLCCM u * bimodRCCM (star (u : AFinite)) := rfl

theorem bimodLCCM_neg (a : AFinite) : bimodLCCM (-a) = -bimodLCCM a := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, map_neg, Matrix.neg_mul, LinearMap.neg_apply,
      Prod.fst_neg, Prod.snd_neg]

theorem bimodRCCM_neg (a : AFinite) : bimodRCCM (-a) = -bimodRCCM a := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp only [bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, map_neg, Matrix.mul_neg, LinearMap.neg_apply,
      Prod.fst_neg, Prod.snd_neg]

/-- ★ **P5.** `Ad(u) = π(u) π°(u*)` has kernel exactly `{1, −1}`. -/
theorem mem_ker_AdH (u : UAF) : u ∈ AdH.ker ↔ (u : AFinite) = 1 ∨ (u : AFinite) = -1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, Units.val_one, AdH_val]
  constructor
  · intro h
    obtain ⟨hl, -, -⟩ := unitary_parts u
    rcases hu : (u : AFinite) with ⟨l, q, m⟩
    rw [hu] at h hl
    have hfun : ∀ x : HFBlock, piWeak (l, q, m) * (x * piColour (star (l, q, m))) = x := fun x => by
      have := congrArg Prod.fst (LinearMap.congr_fun h (x, 0))
      simpa [bimodLCCM, bimodRCCM, L, R_op] using this
    obtain ⟨c, hc0, hW, hC⟩ := scalar_of_conj_id _ _ hfun
    simp only [piWeak_apply, piColour_apply, Prod.star_def] at hW hC
    have e := fun i j => congrFun (congrFun hW i) j
    have f := fun i j => congrFun (congrFun hC i) j
    have h22 := e 2 2
    have h33 := e 3 3
    have h00 := e 0 0
    have h11 := e 1 1
    have h10 := e 1 0
    have f11 := f 1 1
    simp [weakMat, Matrix.one_apply] at h22 h33 h00 h11 h10
    obtain ⟨q00, q10, -, q11⟩ := quatM2_entries q
    -- `λ = λ̄ = c` and `|λ| = 1`, so `c = ±1`
    have hlc : l = c := h22
    have hsl : star l = c := h33
    have hl' : star l * l = 1 := by simpa using hl
    have hcc : c * c = 1 := by rw [hsl, hlc] at hl'; exact hl'
    have hci : c⁻¹ = c := by rw [inv_eq_of_mul_eq_one_right hcc]
    have hsc : star c = c := by rw [hlc] at hsl; exact hsl
    have him : c.im = 0 := by
      have := congrArg Complex.im hsc
      simp at this; linarith
    have hcre : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
    -- the quaternion
    rw [q00] at h00; rw [q11] at h11; rw [q10] at h10
    have hq : q = (c.re : Quaternion ℝ) := by
      have a1 := congrArg Complex.re h00; have a2 := congrArg Complex.im h00
      have b2 := congrArg Complex.im h11
      have c1 := congrArg Complex.re h10; have c2 := congrArg Complex.im h10
      rw [hcre] at a1 a2 b2
      simp at a1 a2 b2 c1 c2
      ext <;> simp <;> linarith
    -- the colour matrix: `m* = c⁻¹ · 1 = c · 1`
    have hm : m = c • 1 := by
      have hms : star m = c • 1 := by
        ext i j
        have := f i.succ j.succ
        simp [colourMat, Matrix.one_apply, hci, Fin.succ_inj] at this ⊢
        rw [← this]
        fin_cases i <;> fin_cases j <;> rfl
      have := congrArg star hms
      rw [star_star, star_smul, star_one] at this
      rw [this, hcre]; simp
    rcases mul_self_eq_one_iff.mp hcc with h1 | h1
    · left
      rw [hlc, hq, hm, h1]; simp
    · right
      rw [hlc, hq, hm, h1]; simp
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp
  · rintro (h | h)
    · rw [h, star_one, bimodLCCM_one, bimodRCCM_one, mul_one]
    · rw [h, star_neg, star_one, bimodLCCM_neg, bimodRCCM_neg, bimodLCCM_one, bimodRCCM_one]
      refine LinearMap.ext fun p => ?_
      simp only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply, neg_neg]

/-- `χ` is trivial on `ker Ad`. -/
theorem chiF_of_mem_ker_AdH {z : UAF} (hz : z ∈ AdH.ker) : chiF z = 1 := by
  rcases (mem_ker_AdH z).1 hz with h | h <;> ext <;> simp [chiF_val, h, Matrix.det_neg] <;> norm_num

/-! ## S5. `ker(Ad ∘ φ) ≅ ℤ/6`, and how each factor acts -/

theorem circle_star_eq_inv (w : Circle) : star (w : ℂ) = (w : ℂ)⁻¹ := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]; rfl

/-- ★ **P6.** `ker(Ad ∘ φ) = {(w, w³, w⁴·1₃) : w⁶ = 1}`. -/
theorem mem_ker_AdH_phi (x : SMGroup) : x ∈ (AdH.comp phi).ker ↔
    (x.1 : ℂ) ^ 6 = 1 ∧ (x.2.1 : Quaternion ℝ) = (((x.1 : ℂ) ^ 3).re : ℝ) ∧
      (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) = ((x.1 : ℂ) ^ 4) • 1 := by
  have hw := circle_star_mul x.1
  set w : ℂ := (x.1 : ℂ)
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, mem_ker_AdH, phi_coe]
  simp only [phiVal, Prod.ext_iff, Prod.fst_one, Prod.snd_one, Prod.fst_neg, Prod.snd_neg]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · have hg : (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) = w • 1 := by
        have := congrArg (fun M => w • M) h3
        simp only [smul_smul] at this
        rw [mul_comm, hw, one_smul] at this; exact this
      refine ⟨by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h1, one_pow], by rw [h2, h1]; simp, ?_⟩
      rw [hg, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h1, one_mul]
    · have hg : (x.2.2 : Matrix (Fin 3) (Fin 3) ℂ) = (-w) • 1 := by
        have := congrArg (fun M => w • M) h3
        simp only [smul_smul, smul_neg] at this
        rw [mul_comm, hw, one_smul] at this; rw [this, neg_smul]
      refine ⟨by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h1]; norm_num, by rw [h2, h1]; simp, ?_⟩
      rw [hg, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h1, neg_one_mul]
  · rintro ⟨h6, hq, hg⟩
    have h3 : w ^ 3 = 1 ∨ w ^ 3 = -1 := by
      apply mul_self_eq_one_iff.mp; rw [← pow_add]; exact h6
    rcases h3 with h3 | h3
    · left
      refine ⟨h3, by rw [hq, h3]; simp, ?_⟩
      rw [hg, smul_smul, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3, one_mul, hw, one_smul]
    · right
      refine ⟨h3, by rw [hq, h3]; simp, ?_⟩
      rw [hg, smul_smul, show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3, neg_one_mul, mul_neg, hw, neg_smul,
        one_smul]

/-- The `U(1)` coordinate of `ker(Ad ∘ φ)`, as a sixth root of unity. -/
noncomputable def kerAdPhiHom : (AdH.comp phi).ker →* rootsOfUnity 6 ℂ :=
  (Circle.toUnits.comp ((MonoidHom.fst _ _).comp (AdH.comp phi).ker.subtype)).codRestrict (rootsOfUnity 6 ℂ)
    (fun x => (mem_rootsOfUnity' 6 _).2 (by simpa using ((mem_ker_AdH_phi x.1).1 x.2).1))

theorem real_unit_quat {r : ℝ} (hr : r * r = 1) : ((r : Quaternion ℝ)) ∈ unitary (Quaternion ℝ) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, ?_⟩ <;> rw [Quaternion.star_coe, ← Quaternion.coe_mul, hr, Quaternion.coe_one]

/-- ★ **P6.** `ker(Ad ∘ φ) ≅ μ₆ ≅ ℤ/6`. -/
noncomputable def kerAdPhiEquiv : (AdH.comp phi).ker ≃* rootsOfUnity 6 ℂ :=
  MulEquiv.ofBijective kerAdPhiHom ⟨by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : (x.1 : ℂ) = (y.1 : ℂ) := by
      have := congrArg (fun z : rootsOfUnity 6 ℂ => ((z : ℂˣ) : ℂ)) hxy
      simpa [kerAdPhiHom] using this
    obtain ⟨-, hx2, hx3⟩ := (mem_ker_AdH_phi x).1 hx
    obtain ⟨-, hy2, hy3⟩ := (mem_ker_AdH_phi y).1 hy
    apply Subtype.ext
    refine Prod.ext (Circle.ext hxy') (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · rw [hx2, hy2, hxy']
    · rw [hx3, hy3, hxy'],
  by
    rintro ⟨ζ, hζ⟩
    have h6 : (ζ : ℂ) ^ 6 = 1 := (mem_rootsOfUnity' 6 ζ).1 hζ
    have hn : ‖(ζ : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h6 (by norm_num)
    set w : Circle := Circle.exp (Complex.arg (ζ : ℂ))
    have hw : (w : ℂ) = ζ := circle_exp_arg_coe hn
    have h3 : (ζ : ℂ) ^ 3 = 1 ∨ (ζ : ℂ) ^ 3 = -1 := by
      apply mul_self_eq_one_iff.mp; rw [← pow_add]; exact h6
    have hr : ((ζ : ℂ) ^ 3).re * ((ζ : ℂ) ^ 3).re = 1 := by rcases h3 with h | h <;> rw [h] <;> simp
    have h12 : ((ζ : ℂ) ^ 4) ^ 3 = 1 := by
      rw [← pow_mul, show 4 * 3 = 6 * 2 by rfl, pow_mul, h6, one_pow]
    let x : SMGroup := (w, ⟨_, real_unit_quat hr⟩, ⟨((ζ : ℂ) ^ 4) • 1, smul_one_mem_su3 h12⟩)
    have hx : x ∈ (AdH.comp phi).ker := by
      rw [mem_ker_AdH_phi]
      exact ⟨by rw [hw, h6], by simp [x, hw], by simp [x, hw]⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext; apply Units.ext
    simp [kerAdPhiHom, x, hw]⟩

/-- The faithful quotient: `(U(1) × SU(2) × SU(3)) / ker(Ad ∘ φ) ≅ Ad(φ(U(1) × SU(2) × SU(3)))`. -/
noncomputable def SMfaithful : SMGroup ⧸ (AdH.comp phi).ker ≃* (AdH.comp phi).range :=
  QuotientGroup.quotientKerEquivRange _

/-- The hypercharge exponents `3Y`. -/
def yExp : Fin 6 → ℤ := ![-3, 1, 0, -6, 4, -2]

theorem yExp_eq (k : Fin 6) : (yExp k : ℝ) = 3 * hyp k := by
  fin_cases k <;> simp [yExp, hyp] <;> norm_num

theorem u1_W (w : Circle) :
    piWeak (phiVal (w, 1, 1)) = diagonal ![1, 1, (w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3] := by
  have hs := circle_star_eq_inv w
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiVal, weakMat, hs]

theorem u1_C (w : Circle) :
    piColour (star (phiVal (w, 1, 1))) = diagonal ![((w : ℂ)⁻¹) ^ 3, (w : ℂ), (w : ℂ), (w : ℂ)] := by
  have hs := circle_star_eq_inv w
  ext i j; fin_cases i <;> fin_cases j <;> simp [phiVal, colourMat, hs, Prod.star_def, Matrix.one_apply]

theorem u1_exp (w : Circle) (i j : Fin 4) :
    ![1, 1, (w : ℂ) ^ 3, ((w : ℂ)⁻¹) ^ 3] i * ![((w : ℂ)⁻¹) ^ 3, (w : ℂ), (w : ℂ), (w : ℂ)] j =
      (w : ℂ) ^ yExp (node i j) := by
  have h0 : (w : ℂ) ≠ 0 := Circle.coe_ne_zero w
  fin_cases i <;> fin_cases j <;> simp [yExp, node, _root_.zpow_neg, inv_pow] <;> field_simp <;> ring

/-- ★ **P7, `U(1)`.** `Ad(φ(w, 1, 1))` scales particle entry `(i, j)` by `w^{3Y}`. -/
theorem AdH_phi_u1_entry (w : Circle) (i j : Fin 4) :
    (AdH (phi (w, 1, 1)) : Module.End ℝ HFGen) (entry i j) = ((w : ℂ) ^ yExp (node i j)) • entry i j := by
  rw [AdH_apply]
  refine Prod.ext ?_ ?_
  · simp only [phi_coe, entry, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, u1_W, Prod.smul_fst]
    rw [show piColour (star (phiVal (w, 1, 1))) = _ from u1_C w]
    ext a b
    rw [conj_single_apply, Matrix.smul_apply, single_apply, ← u1_exp w i j]
    simp only [diagonal_apply, smul_eq_mul]
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, eq_comm]
  · simp [entry, bimodLCCM, bimodRCCM, L, R_op]

theorem quatM2_star (q : Quaternion ℝ) : quatM2 (star q) = (quatM2 q)ᴴ := by
  obtain ⟨a0, a1, a2, a3⟩ := quatM2_entries q
  obtain ⟨b0, b1, b2, b3⟩ := quatM2_entries (star q)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [conjTranspose_apply, a0, a1, a2, a3, b0, b1, b2, b3, Complex.conj_ofReal] <;> ring

/-- ★ **P7, `SU(2)`.** `quatM2 q` on the particle rows `↑L, ↓L`; `(quatM2 q)ᴴ` on the matching antiparticle columns;
the right-handed weak indices untouched (`weakMat 1 ·` is the identity on them). -/
theorem AdH_phi_su2 (q : unitary (Quaternion ℝ)) (p : HFGen) :
    (AdH (phi (1, q, 1)) : Module.End ℝ HFGen) p =
      (weakMat 1 (quatM2 q) * p.1, p.2 * weakMat 1 (quatM2 q)ᴴ) := by
  rw [AdH_apply]
  simp only [phi_coe, phiVal, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, piWeak_apply, piColour_apply, Prod.star_def, OneMemClass.coe_one, quatM2_star]
  simp [Circle.coe_one, colourMat_one]

/-- ★ **P7, `SU(3)`.** On particles, colour acts by `x ↦ x · colourMat 1 gᴴ`: the colour vector transforms by `ḡ`. -/
theorem AdH_phi_su3 (g : Matrix.specialUnitaryGroup (Fin 3) ℂ) (p : HFGen) :
    ((AdH (phi (1, 1, g)) : Module.End ℝ HFGen) p).1 = p.1 * colourMat 1 (g : Matrix (Fin 3) (Fin 3) ℂ)ᴴ := by
  rw [AdH_apply]
  simp only [phi_coe, phiVal, bimodLCCM, bimodRCCM, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, piWeak_apply, piColour_apply, Prod.star_def, OneMemClass.coe_one]
  simp [Circle.coe_one, weakMat_one]
  rfl

/-! ## S6. Witnesses -/

/-- `[VW]` **G-W3.** `(e^{iπ/3}, −1, e^{4πi/3}·1₃)` acts trivially on `H_F` but is not in `ker φ`: the triple's
action adds a `ℤ/2` (`−1 ∈ A_F`) to CCM's `μ₃`. -/
theorem g_W3 : ∃ x ∈ (AdH.comp phi).ker, x ∉ phi.ker := by
  set w : Circle := Circle.exp (Real.pi / 3)
  have hw3 : (w : ℂ) ^ 3 = -1 := by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, show ((3 : ℕ) • (Real.pi / 3)) = Real.pi by simp; ring,
      Circle.coe_exp]
    simpa using Complex.exp_pi_mul_I
  have hw12 : ((w : ℂ) ^ 4) ^ 3 = 1 := by
    rw [← pow_mul, show 4 * 3 = 3 * 4 by rfl, pow_mul, hw3]; norm_num
  let x : SMGroup := (w, -1, ⟨((w : ℂ) ^ 4) • 1, smul_one_mem_su3 hw12⟩)
  refine ⟨x, ?_, ?_⟩
  · rw [mem_ker_AdH_phi]
    refine ⟨by rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hw3]; norm_num, ?_, rfl⟩
    simp [x, hw3, Unitary.coe_neg]
  · rw [mem_ker_phi]
    rintro ⟨h, -, -⟩
    have := congrArg (fun z : Quaternion ℝ => z.re) h
    simp [x, Unitary.coe_neg, Quaternion.re_one] at this
    norm_num at this

/-- **P8 (G-W4).** With `ζ = e^{iπ/7}` (`ζ¹² ≠ 1`), `Ad(1, 1, ζ·1₃)` is not in `Ad(SU(A_F))`: unimodularity removes
the phase on the quark lines. -/
theorem baryonPhase_not_unimodular :
    ∃ u : UAF, (u : AFinite) = (1, 1, ((Circle.exp (Real.pi / 7) : Circle) : ℂ) • 1) ∧ AdH u ∉ SUAF.map AdH := by
  set ζ : Circle := Circle.exp (Real.pi / 7)
  have hz := circle_star_mul ζ
  have hz' : (ζ : ℂ) * star (ζ : ℂ) = 1 := by rw [mul_comm]; exact hz
  have hzc : (ζ : ℂ) * (starRingEnd ℂ) (ζ : ℂ) = 1 := hz'
  have hzc' : (starRingEnd ℂ) (ζ : ℂ) * (ζ : ℂ) = 1 := hz
  have hmem : ((1 : ℂ), (1 : Quaternion ℝ), (ζ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∈ unitary AFinite := by
    rw [Unitary.mem_iff]
    refine ⟨Prod.ext ?_ (Prod.ext ?_ ?_), Prod.ext ?_ (Prod.ext ?_ ?_)⟩ <;>
      simp [Prod.star_def, star_smul, smul_smul, hzc, hzc']
  refine ⟨⟨_, hmem⟩, rfl, ?_⟩
  rintro ⟨v, hv, hAd⟩
  have hk : v⁻¹ * ⟨_, hmem⟩ ∈ AdH.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hAd, inv_mul_cancel]
  have hchi := chiF_of_mem_ker_AdH hk
  rw [map_mul, map_inv, inv_mul_eq_one] at hchi
  have h4 := (mem_SUAF_iff v).1 hv
  rw [hchi, Units.ext_iff] at h4
  simp [chiF_val, Matrix.det_smul] at h4
  rw [← pow_mul, ← Circle.coe_pow, ← Circle.exp_nsmul] at h4
  have h' : Circle.exp (((3 * 4 : ℕ)) • (Real.pi / 7)) = 1 := Circle.ext (by simpa using h4)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h'
  have hpi := Real.pi_pos
  simp only [nsmul_eq_mul] at hn
  have : (n : ℝ) * 7 = 6 := by push_cast at hn; nlinarith
  have hn' : (n : ℤ) * 7 = 6 := by exact_mod_cast this
  omega

/-- **P9 (G-W5).** `Ad(i, 1, 1)` is in `Ad(SU(A_F))` but not in `Ad(φ(U(1) × SU(2) × SU(3)))`: the finite quotient
contains elements outside the Standard Model group. -/
theorem I11_not_SM :
    ∃ u ∈ SUAF, (u : AFinite) = (Complex.I, 1, 1) ∧ AdH u ∉ phi.range.map AdH := by
  have hI : star Complex.I * Complex.I = 1 := by simp [Complex.conj_I]
  refine ⟨lamUnit Complex.I hI, ?_, rfl, ?_⟩
  · rw [mem_SUAF_iff, Units.ext_iff]; simp [Complex.I_pow_four]
  · rintro ⟨v, hv, hAd⟩
    have hk : v⁻¹ * lamUnit Complex.I hI ∈ AdH.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hAd, inv_mul_cancel]
    have hchi := chiF_of_mem_ker_AdH hk
    rw [map_mul, map_inv, inv_mul_eq_one] at hchi
    rw [range_phi] at hv
    have h1 : chiF v = 1 := (Subgroup.mem_inf.mp hv).2
    rw [h1, Units.ext_iff] at hchi
    simp at hchi
    have := congrArg Complex.re hchi
    simp at this

end Compatibility.NCG
