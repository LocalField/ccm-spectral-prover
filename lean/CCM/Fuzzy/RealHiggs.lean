import CCM.Fuzzy.RealCovariance

/-!
# The Higgs field of the real form: doublet coordinates `φ ∈ M_N(ℝ) ⊗ ℍ` (link 5)

§1, the finite one-forms. D(Y) acts on the particle copy by `x ↦ Σ c M x N` with `M ∈ {e02, e20, e13, e31}` (L ↔ R rows)
and `N ∈ {e00, ePc}` (lepton, quark columns); its Majorana and antiparticle parts commute with the algebra. Hence
(`oneForm_F`)

    π_F(a) [D(Y), π_F(b)] = Ω(P₁, P₂),   P₁ = diag(λ_a, λ̄_a)(Q_b − diag(λ_b, λ̄_b)),   P₂ = −Q_a(Q_b − diag(λ_b, λ̄_b)),

where `Ω(P₁, P₂)` acts as `x ↦ B x N`, with `B` holding `diag(Ȳ) P₁` in the lower (R ← L) block and `P₂ diag(Y)` in the
upper (L ← R) block. For `a, b ∈ A_F` both `P`s are quaternions (`quatM2`).

§2, the real Higgs carrier. With `Ψ(φ₁, φ₂) = Σ_ij (E_ij ⊗ 1) ⊗ Ω(φ₁ ij, φ₂ ij)` and `H(φ) = Ψ(φ^†, φ)`
(`(φ^†)_ij = (φ_ji)*`):
* `higgsPhi_mem`, `higgsPhi_conjTranspose`: `H(φ)` lies in the real Higgs carrier and is Hermitian;
* `exists_higgsPhi`: every Hermitian element of the real Higgs carrier is `H(φ)` for some `φ` (it **fills**);
* `higgsPhi_injective`: `φ ↦ H(φ)` is injective as soon as one Yukawa `Y_ν, Y_e, Y_u, Y_d` is nonzero.
So `φ ∈ M_N(ℝ) ⊗ ℍ` (real dimension `4N²`, one doublet per matrix unit) is an exact coordinate system for the real
form's Higgs fields.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy

/-! ## §1  The finite one-forms -/

/-- `diag(c₀, c₁) · P` in rows `2, 3`, columns `0, 1`. -/
noncomputable def lowBlk (P : Matrix (Fin 2) (Fin 2) ℂ) (c₀ c₁ : ℂ) : HFBlock :=
  !![0, 0, 0, 0; 0, 0, 0, 0; c₀ * P 0 0, c₀ * P 0 1, 0, 0; c₁ * P 1 0, c₁ * P 1 1, 0, 0]

/-- `P · diag(c₀, c₁)` in rows `0, 1`, columns `2, 3`. -/
noncomputable def upBlk (P : Matrix (Fin 2) (Fin 2) ℂ) (c₀ c₁ : ℂ) : HFBlock :=
  !![0, 0, P 0 0 * c₀, P 0 1 * c₁; 0, 0, P 1 0 * c₀, P 1 1 * c₁; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The coefficient matrix of a finite one-form on one column type (`yU`, `yD` the up/down Yukawas). -/
noncomputable def blkB (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) : HFBlock := lowBlk P₁ (star yU) (star yD) + upBlk P₂ yU yD

/-- `Ω(P₁, P₂)`: the finite one-form with lower block `P₁`, upper block `P₂`. -/
noncomputable def omegaF (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) : HFGen →ₗ[ℝ] HFGen :=
  mk4 (term 1 (blkB P₁ P₂ Y.nu Y.e) e00 + term 1 (blkB P₁ P₂ Y.u Y.d) ePc) 0 0 0

/-- `diag(λ, λ̄)`, the image of `λ ∈ ℂ ⊂ ℍ`. -/
noncomputable def dg (l : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![l, 0; 0, star l]

/-- `P₁(a, b) = diag(λ_a, λ̄_a)(Q_b − diag(λ_b, λ̄_b))`. -/
noncomputable def P1 (a b : AFinite) : Matrix (Fin 2) (Fin 2) ℂ := dg a.1 * (quatM2 b.2.1 - dg b.1)
/-- `P₂(a, b) = −Q_a(Q_b − diag(λ_b, λ̄_b))`. -/
noncomputable def P2 (a b : AFinite) : Matrix (Fin 2) (Fin 2) ℂ := -(quatM2 a.2.1 * (quatM2 b.2.1 - dg b.1))

theorem oneForm_coeff (la lb : ℂ) (Qa Qb : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) :
    yU • (weakMat la Qa * (e02 * weakMat lb Qb - weakMat lb Qb * e02)) +
        star yU • (weakMat la Qa * (e20 * weakMat lb Qb - weakMat lb Qb * e20)) +
        yD • (weakMat la Qa * (e13 * weakMat lb Qb - weakMat lb Qb * e13)) +
        star yD • (weakMat la Qa * (e31 * weakMat lb Qb - weakMat lb Qb * e31)) =
      blkB (dg la * (Qb - dg lb)) (-(Qa * (Qb - dg lb))) yU yD := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakMat, blkB, lowBlk, upBlk, dg, e02, e20, e13, e31, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

theorem e20_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) : e20 * (colourMat l m * Z) = l • (e20 * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem weakMat_e20 (l : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (Z : HFBlock) : weakMat l Q * (e20 * Z) = l • (e20 * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [e20, weakMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem e02_weakMat (l : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) (Z : HFBlock) : e02 * (weakMat l Q * Z) = l • (e02 * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, weakMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem colourMat_e02 (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) : colourMat l m * (e02 * Z) = l • (e02 * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [e02, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem e00_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) :
    e00 * (colourMat l m * Z) = colourMat l m * (e00 * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [e00, colourMat, Matrix.mul_apply, Fin.sum_univ_four]
theorem ePc_colourMat (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (Z : HFBlock) :
    ePc * (colourMat l m * Z) = colourMat l m * (ePc * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- ★★ **The finite one-forms.** `π_F(a) [D(Y), π_F(b)] = Ω(P₁(a, b), P₂(a, b))`. -/
theorem oneForm_F (Y : Yukawa) (a b : AFinite) :
    bimodLCCM a * (diracY Y * bimodLCCM b - bimodLCCM b * diracY Y) = omegaF (P1 a b) (P2 a b) Y := by
  obtain ⟨la, qa, ma⟩ := a; obtain ⟨lb, qb, mb⟩ := b
  have hlep := oneForm_coeff la lb (quatM2 qa) (quatM2 qb) Y.nu Y.e
  have hq := oneForm_coeff la lb (quatM2 qa) (quatM2 qb) Y.u Y.d
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply,
      diracY_apply, omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, piWeak_apply, piColour_apply,
      LinearMap.zero_apply, add_zero, P1, P2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    rw [← hlep, ← hq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, Matrix.mul_assoc, e20_colourMat, weakMat_e20]
    abel
  · simp only [Module.End.mul_apply, LinearMap.sub_apply, bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply,
      diracY_apply, omegaF, mk4_apply, LinearMap.zero_apply, add_zero, piWeak_apply, piColour_apply,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, e02_weakMat,
      colourMat_e02, e00_colourMat, ePc_colourMat, sub_self]
    exact Matrix.mul_zero _


/-! ### Linearity and adjoints of `Ω` -/

theorem blkB_add (P₁ P₂ P₁' P₂' : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) :
    blkB (P₁ + P₁') (P₂ + P₂') yU yD = blkB P₁ P₂ yU yD + blkB P₁' P₂' yU yD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blkB, lowBlk, upBlk] <;> ring

theorem blkB_smul (r : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) :
    blkB ((r : ℂ) • P₁) ((r : ℂ) • P₂) yU yD = (r : ℂ) • blkB P₁ P₂ yU yD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blkB, lowBlk, upBlk] <;> ring

theorem blkB_conjTranspose (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (yU yD : ℂ) :
    (blkB P₁ P₂ yU yD)ᴴ = blkB P₂ᴴ P₁ᴴ yU yD := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blkB, lowBlk, upBlk, conjTranspose_apply, mul_comm]

theorem omegaF_add (P₁ P₂ P₁' P₂' : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) :
    omegaF (P₁ + P₁') (P₂ + P₂') Y = omegaF P₁ P₂ Y + omegaF P₁' P₂' Y := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply, add_zero,
      blkB_add, Matrix.add_mul, Prod.fst_add]; abel
  · simp [omegaF, mk4_apply]

theorem omegaF_smul (r : ℝ) (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) :
    omegaF ((r : ℂ) • P₁) ((r : ℂ) • P₂) Y = r • omegaF P₁ P₂ Y := by
  refine LinearMap.ext fun x => Prod.ext ?_ ?_
  · simp only [omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply, add_zero,
      blkB_smul, Matrix.smul_mul, LinearMap.smul_apply, Prod.smul_fst, smul_add]
    ext i j; rfl
  · simp [omegaF, mk4_apply]

theorem omegaF_csmul (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (c : ℂ) (x : HFGen) :
    omegaF P₁ P₂ Y (c • x) = c • omegaF P₁ P₂ Y x := by
  refine Prod.ext ?_ ?_ <;> simp [omegaF, mk4_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

theorem omegaF_adjoint (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (x y : HFGen) :
    frobPairGen (omegaF P₁ P₂ Y x) y = frobPairGen x (omegaF P₂ᴴ P₁ᴴ Y y) := by
  simp only [frobPairGen, omegaF, mk4_apply, LinearMap.add_apply, term_apply, one_smul, LinearMap.zero_apply,
    add_zero, frobPair_add_left, frobPair_add_right, frobPair_mulLR, blkB_conjTranspose, e00_conjTranspose,
    ePc_conjTranspose, frobPair_zero_left]
  simp [frobPair]

theorem fmat_omegaF_conjTranspose (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) :
    (fmat (omegaF P₁ P₂ Y))ᴴ = fmat (omegaF P₂ᴴ P₁ᴴ Y) := by
  ext v u
  simp only [conjTranspose_apply, fmat]
  show star (ccoef u (omegaF P₁ P₂ Y (cu v))) = ccoef v (omegaF P₂ᴴ P₁ᴴ Y (cu u))
  rw [← frobPairGen_cu_left, ← frobPairGen_cu_left, ← omegaF_adjoint, frobPairGen_conj_symm, star_star]

/-! ## §2  The real Higgs carrier in doublet coordinates -/

/-- `λ ∈ ℂ ⊂ ℍ`. -/
def iq (z : ℂ) : Quaternion ℝ := ⟨z.re, z.im, 0, 0⟩

theorem quatM2_iq (z : ℂ) : quatM2 (iq z) = dg z := by
  rw [quatM2_apply]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [iq, dg, qI, qJ, qK, Algebra.algebraMap_eq_smul_one, Complex.ext_iff]

theorem P1_eq (a b : AFinite) : P1 a b = quatM2 (iq a.1 * (b.2.1 - iq b.1)) := by
  rw [P1, map_mul, map_sub, quatM2_iq, quatM2_iq]
theorem P2_eq (a b : AFinite) : P2 a b = quatM2 (-(a.2.1 * (b.2.1 - iq b.1))) := by
  rw [P2, map_neg, map_mul, map_sub, quatM2_iq]

theorem fmat_oneForm (Y : Yukawa) (a b : AFinite) :
    piF a * (fmat (diracY Y) * piF b - piF b * fmat (diracY Y)) = fmat (omegaF (P1 a b) (P2 a b) Y) := by
  have hD : ∀ (c : ℂ) (x : HFGen), diracY Y (c • x) = c • diracY Y x := (isCLinearGen_diracY Y).map_csmul
  have hX : ∀ (c : ℂ) (x : HFGen), (diracY Y * bimodLCCM b - bimodLCCM b * diracY Y) (c • x) =
      c • (diracY Y * bimodLCCM b - bimodLCCM b * diracY Y) x := by
    intro c x; simp only [LinearMap.sub_apply, Module.End.mul_apply, bimodLCCM_csmul, hD, smul_sub]
  rw [← oneForm_F, fmat_mul (bimodLCCM_csmul a), fmat_sub, fmat_mul hD, fmat_mul (bimodLCCM_csmul b)]; rfl

variable {N : ℕ}

/-- `Ω` at quaternion coordinates, as a real-linear map of `(φ₁, φ₂)`. -/
noncomputable def omegaQ (Y : Yukawa) : Quaternion ℝ × Quaternion ℝ →ₗ[ℝ] Matrix (Fin 32) (Fin 32) ℂ where
  toFun p := fmat (omegaF (quatM2 p.1) (quatM2 p.2) Y)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, omegaF_add, fmat_add]
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    rw [show r • quatM2 p.1 = (r : ℂ) • quatM2 p.1 from (Complex.coe_smul r _).symm,
      show r • quatM2 p.2 = (r : ℂ) • quatM2 p.2 from (Complex.coe_smul r _).symm, omegaF_smul, fmat_rsmul,
      Complex.coe_smul]; rfl

/-- `Ψ(φ₁, φ₂) = Σ_ij (E_ij ⊗ 1) ⊗ Ω(φ₁ ij, φ₂ ij)`. -/
noncomputable def PsiH (N : ℕ) (Y : Yukawa) :
    Matrix (Fin N) (Fin N) (Quaternion ℝ) × Matrix (Fin N) (Fin N) (Quaternion ℝ) →ₗ[ℝ]
      Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ where
  toFun p := ∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (p.1 i j, p.2 i j)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ((p.1 i j + q.1 i j, p.2 i j + q.2 i j) : Quaternion ℝ × Quaternion ℝ) = (p.1 i j, p.2 i j) + (q.1 i j, q.2 i j)
      from rfl, map_add, kronecker_add]
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show ((r • p.1 i j, r • p.2 i j) : Quaternion ℝ × Quaternion ℝ) = r • (p.1 i j, p.2 i j) from rfl, map_smul]
    ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩; simp [kroneckerMap_apply, Complex.real_smul]; ring

/-- `φ^†`: `(φ^†)_ij = (φ_ji)*`. -/
def qdag (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) : Matrix (Fin N) (Fin N) (Quaternion ℝ) := fun i j => star (φ j i)

/-- ★ **The Higgs field at doublet coordinates** `φ ∈ M_N(ℝ) ⊗ ℍ`: `H(φ) = Ψ(φ^†, φ)`. -/
noncomputable def higgsPhi (N : ℕ) (Y : Yukawa) (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) :=
  PsiH N Y (qdag φ, φ)

theorem PsiH_conjTranspose (Y : Yukawa) (φ₁ φ₂ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) :
    (PsiH N Y (φ₁, φ₂))ᴴ = PsiH N Y (qdag φ₂, qdag φ₁) := by
  show (∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (φ₁ i j, φ₂ i j))ᴴ =
    ∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (qdag φ₂ i j, qdag φ₁ i j)
  simp only [conjTranspose_sum, conjTranspose_kronecker, conjTranspose_one, conjTranspose_single, star_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  show (fmat (omegaF (quatM2 (φ₁ j i)) (quatM2 (φ₂ j i)) Y))ᴴ = fmat (omegaF (quatM2 (star (φ₂ j i))) (quatM2 (star (φ₁ j i))) Y)
  rw [fmat_omegaF_conjTranspose, quatM2_star, quatM2_star]

theorem qdag_qdag (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) : qdag (qdag φ) = φ := by
  funext i j; exact star_star _

/-- `H(φ)` is Hermitian. -/
theorem higgsPhi_conjTranspose (Y : Yukawa) (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) :
    (higgsPhi N Y φ)ᴴ = higgsPhi N Y φ := by
  rw [higgsPhi, PsiH_conjTranspose]
  rw [qdag_qdag]


theorem qdag_add (φ ψ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) : qdag (φ + ψ) = qdag φ + qdag ψ := by
  funext i j; exact star_add _ _

theorem qdag_sub (φ ψ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) : qdag (φ - ψ) = qdag φ - qdag ψ := by
  funext i j; exact star_sub _ _

theorem qdag_smul (r : ℝ) (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) : qdag (r • φ) = r • qdag φ := by
  funext i j; exact Quaternion.star_smul r (φ j i)

theorem higgsPhi_sub (Y : Yukawa) (φ ψ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) :
    higgsPhi N Y (φ - ψ) = higgsPhi N Y φ - higgsPhi N Y ψ := by
  rw [higgsPhi, higgsPhi, higgsPhi, ← map_sub, qdag_sub]; rfl

/-! ### Lands in: every `Ψ(φ₁, φ₂)` is a sum of generators `x[Φ⁰, y]` -/

theorem rc_single (i j : Fin N) : rc (single i j (1 : ℝ)) = single i j (1 : ℂ) := by
  ext a b; simp only [rc, Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp

/-- `L(M) ⊗ Ω(p)` in `Ψ` form. -/
theorem kron_omegaQ (Y : Yukawa) (M : Matrix (Fin N) (Fin N) ℝ) (p : Quaternion ℝ × Quaternion ℝ) :
    (rc M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y p =
      PsiH N Y (fun i j => M i j • p.1, fun i j => M i j • p.2) := by
  show _ = ∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (M i j • p.1, M i j • p.2)
  have hm : rc M = ∑ i, ∑ j, (M i j : ℂ) • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single (rc M)]
    simp [rc, Matrix.smul_single]
  simp only [hm, kron_sum_left]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show ((M i j • p.1, M i j • p.2) : Quaternion ℝ × Quaternion ℝ) = M i j • p from rfl, map_smul]
  ext ⟨⟨a, b⟩, f⟩ ⟨⟨c, d⟩, g⟩
  simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Complex.real_smul]
  split_ifs <;> simp <;> ring

/-- A generator of the real Higgs carrier, computed: `L(m)π_F(a) [Φ⁰, L(n)π_F(b)] = L(mn) ⊗ Ω(P₁(a,b), P₂(a,b))`. -/
theorem higgs_gen (Y : Yukawa) (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) :
    pM (rc m) a * (vacPhi N (diracY Y) * pM (rc n) b - pM (rc n) b * vacPhi N (diracY Y)) =
      (rc (m * n) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ fmat (omegaF (P1 a b) (P2 a b) Y) := by
  rw [vacPhi_comm, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, fmat_oneForm, rc_mul]

theorem higgs_gen_mem (Y : Yukawa) (m n : Matrix (Fin N) (Fin N) ℝ) (a b : AFinite) :
    pM (rc m) a * (vacPhi N (diracY Y) * pM (rc n) b - pM (rc n) b * vacPhi N (diracY Y)) ∈
      LinearMap.range (PsiH N Y) := by
  rw [higgs_gen, P1_eq, P2_eq]
  exact ⟨_, (kron_omegaQ Y (m * n) (_, _)).symm⟩

/-- The real Higgs carrier lies in the range of `Ψ`. -/
theorem higgsReal_le_range (Y : Yukawa) : higgsReal N (diracY Y) ≤ LinearMap.range (PsiH N Y) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  change x ∈ realAlg N at hx
  change y ∈ realAlg N at hy
  rw [realAlg_eq_span] at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx' =>
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨⟨m, a⟩, rfl⟩ := hx'; obtain ⟨⟨n, b⟩, rfl⟩ := hy'
      exact higgs_gen_mem Y m n a b
    | zero => simp
    | add y z _ _ hy hz =>
      have e : x * (vacPhi N (diracY Y) * (y + z) - (y + z) * vacPhi N (diracY Y)) =
          x * (vacPhi N (diracY Y) * y - y * vacPhi N (diracY Y)) +
            x * (vacPhi N (diracY Y) * z - z * vacPhi N (diracY Y)) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]; abel
      rw [e]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have e : x * (vacPhi N (diracY Y) * (r • y) - (r • y) * vacPhi N (diracY Y)) =
          r • (x * (vacPhi N (diracY Y) * y - y * vacPhi N (diracY Y))) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      rw [e]; exact Submodule.smul_mem _ r hy
  | zero => simp
  | add x z _ _ hx hz => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ r hx

theorem iq_one : iq 1 = 1 := by ext <;> simp [iq] <;> rfl
theorem iq_zero : iq 0 = 0 := by ext <;> simp [iq] <;> rfl

/-- Every `Ψ(φ₁, φ₂)` lies in the real Higgs carrier. -/
theorem PsiH_mem (Y : Yukawa) (p : Matrix (Fin N) (Fin N) (Quaternion ℝ) × Matrix (Fin N) (Fin N) (Quaternion ℝ)) :
    PsiH N Y p ∈ higgsReal N (diracY Y) := by
  show ∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (p.1 i j, p.2 i j) ∈ _
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show ((p.1 i j, p.2 i j) : Quaternion ℝ × Quaternion ℝ) = (p.1 i j, 0) + (0, p.2 i j) by simp, map_add,
    kronecker_add]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨pM (rc (single i j 1)) ((1, 0, 0) : AFinite), pM_rc_mem _ _,
    pM (rc 1) ((0, p.1 i j, 0) : AFinite), pM_rc_mem _ _, ?_⟩) (Submodule.subset_span
    ⟨pM (rc (single i j 1)) ((0, 1, 0) : AFinite), pM_rc_mem _ _, pM (rc 1) ((0, -p.2 i j, 0) : AFinite),
      pM_rc_mem _ _, ?_⟩)
  · rw [higgs_gen, Matrix.mul_one, rc_single, P1_eq, P2_eq]
    show _ = _ ⊗ₖ omegaQ Y (_, _)
    congr 3 <;> simp [iq_one, iq_zero]
  · rw [higgs_gen, Matrix.mul_one, rc_single, P1_eq, P2_eq]
    show _ = _ ⊗ₖ omegaQ Y (_, _)
    congr 3 <;> simp [iq_one, iq_zero]

/-- ★ **`H(φ)` lies in the real Higgs carrier.** -/
theorem higgsPhi_mem (Y : Yukawa) (φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)) :
    higgsPhi N Y φ ∈ higgsReal N (diracY Y) :=
  PsiH_mem Y _

/-- ★★ **It fills**: every Hermitian element of the real Higgs carrier is `H(φ)`. -/
theorem exists_higgsPhi (Y : Yukawa) {H : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ}
    (hH : H ∈ higgsReal N (diracY Y)) (hS : Hᴴ = H) : ∃ φ, higgsPhi N Y φ = H := by
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := higgsReal_le_range Y hH
  refine ⟨(1 / 2 : ℝ) • (φ₂ + qdag φ₁), ?_⟩
  have e : higgsPhi N Y ((1 / 2 : ℝ) • (φ₂ + qdag φ₁)) =
      (1 / 2 : ℝ) • (PsiH N Y (φ₁, φ₂) + PsiH N Y (qdag φ₂, qdag φ₁)) := by
    rw [higgsPhi, ← map_add, ← map_smul, qdag_smul, qdag_add, qdag_qdag, add_comm (qdag φ₂)]; rfl
  rw [e, ← PsiH_conjTranspose, hS, ← two_smul ℝ, smul_smul]; norm_num

/-! ### Injective as soon as one Yukawa is nonzero -/

theorem PsiH_apply (Y : Yukawa) (p : Matrix (Fin N) (Fin N) (Quaternion ℝ) × Matrix (Fin N) (Fin N) (Quaternion ℝ))
    (a b c d : Fin N) (f g : Fin 32) :
    PsiH N Y p ((a, b), f) ((c, d), g) = if b = d then omegaQ Y (p.1 a c, p.2 a c) f g else 0 := by
  show (∑ i, ∑ j, (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⊗ₖ omegaQ Y (p.1 i j, p.2 i j))
    ((a, b), f) ((c, d), g) = _
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hbd : b = d
  · simp [hbd, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp [hbd]

theorem quat_eq_zero_col0 {q : Quaternion ℝ} (h0 : quatM2 q 0 0 = 0) (h1 : quatM2 q 1 0 = 0) : q = 0 := by
  rw [quatM2_apply] at h0 h1
  simp [qI, qJ, qK, Matrix.algebraMap_eq_diagonal, Complex.ext_iff] at h0 h1
  obtain ⟨a, b⟩ := h0; obtain ⟨c, d⟩ := h1
  ext <;> simp [*] <;> rfl

theorem quat_eq_zero_col1 {q : Quaternion ℝ} (h0 : quatM2 q 0 1 = 0) (h1 : quatM2 q 1 1 = 0) : q = 0 := by
  rw [quatM2_apply] at h0 h1
  simp [qI, qJ, qK, Matrix.algebraMap_eq_diagonal, Complex.ext_iff] at h0 h1
  obtain ⟨a, b⟩ := h0; obtain ⟨c, d⟩ := h1
  ext <;> simp [*] <;> rfl

theorem omegaF_lepton (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (k r : Fin 4) :
    (omegaF P₁ P₂ Y (single k 0 1, 0)).1 r 0 = blkB P₁ P₂ Y.nu Y.e r k := by
  fin_cases k <;> fin_cases r <;>
    simp [omegaF, Matrix.mul_apply, Fin.sum_univ_four, e00, ePc, Matrix.single_apply]

theorem omegaF_quark (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ) (Y : Yukawa) (k r : Fin 4) :
    (omegaF P₁ P₂ Y (single k 1 1, 0)).1 r 1 = blkB P₁ P₂ Y.u Y.d r k := by
  fin_cases k <;> fin_cases r <;>
    simp [omegaF, Matrix.mul_apply, Fin.sum_univ_four, e00, ePc, Matrix.single_apply]

theorem omegaF_snd_eq_zero {Y : Yukawa} (hY : Y.nu ≠ 0 ∨ Y.e ≠ 0 ∨ Y.u ≠ 0 ∨ Y.d ≠ 0)
    {P₁ : Matrix (Fin 2) (Fin 2) ℂ} {q : Quaternion ℝ} (h : omegaF P₁ (quatM2 q) Y = 0) : q = 0 := by
  have hl : ∀ k r, blkB P₁ (quatM2 q) Y.nu Y.e r k = 0 := fun k r => by
    rw [← omegaF_lepton, h]; rfl
  have hq : ∀ k r, blkB P₁ (quatM2 q) Y.u Y.d r k = 0 := fun k r => by
    rw [← omegaF_quark, h]; rfl
  have l20 := hl 2 0; have l21 := hl 2 1; have l30 := hl 3 0; have l31 := hl 3 1
  have q20 := hq 2 0; have q21 := hq 2 1; have q30 := hq 3 0; have q31 := hq 3 1
  simp only [blkB, lowBlk, upBlk, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, zero_add] at l20 l21 l30 l31 q20 q21 q30 q31
  rcases hY with hY | hY | hY | hY
  · exact quat_eq_zero_col0 ((mul_eq_zero.mp l20).resolve_right hY) ((mul_eq_zero.mp l21).resolve_right hY)
  · exact quat_eq_zero_col1 ((mul_eq_zero.mp l30).resolve_right hY) ((mul_eq_zero.mp l31).resolve_right hY)
  · exact quat_eq_zero_col0 ((mul_eq_zero.mp q20).resolve_right hY) ((mul_eq_zero.mp q21).resolve_right hY)
  · exact quat_eq_zero_col1 ((mul_eq_zero.mp q30).resolve_right hY) ((mul_eq_zero.mp q31).resolve_right hY)

theorem omegaQ_snd_eq_zero {Y : Yukawa} (hY : Y.nu ≠ 0 ∨ Y.e ≠ 0 ∨ Y.u ≠ 0 ∨ Y.d ≠ 0) {q₁ q₂ : Quaternion ℝ}
    (h : omegaQ Y (q₁, q₂) = 0) : q₂ = 0 :=
  omegaF_snd_eq_zero hY (P₁ := quatM2 q₁)
    (eq_zero_of_dc (fun p => omegaF_csmul _ _ Y Complex.I p) fun u v => congrFun (congrFun h v) u)

theorem higgsPhi_eq_zero {Y : Yukawa} (hY : Y.nu ≠ 0 ∨ Y.e ≠ 0 ∨ Y.u ≠ 0 ∨ Y.d ≠ 0)
    {φ : Matrix (Fin N) (Fin N) (Quaternion ℝ)} (h : higgsPhi N Y φ = 0) : φ = 0 := by
  refine Matrix.ext fun i j => omegaQ_snd_eq_zero hY (q₁ := qdag φ i j) ?_
  ext f g
  have := congrFun (congrFun h ((i, i), f)) ((j, i), g)
  rw [higgsPhi, PsiH_apply, if_pos rfl] at this
  exact this

/-- ★★ **`φ ↦ H(φ)` is injective** as soon as one of `Y_ν, Y_e, Y_u, Y_d` is nonzero. -/
theorem higgsPhi_injective {Y : Yukawa} (hY : Y.nu ≠ 0 ∨ Y.e ≠ 0 ∨ Y.u ≠ 0 ∨ Y.d ≠ 0) :
    Function.Injective (higgsPhi N Y) := fun φ ψ h => by
  have : higgsPhi N Y (φ - ψ) = 0 := by rw [higgsPhi_sub, h, sub_self]
  exact sub_eq_zero.mp (higgsPhi_eq_zero hY this)

/-! ### At the model's coordinates -/

/-- ★★ **The real form's Higgs fields at `D_F = modelOp θ`**: `H(φ)` lands in the real Higgs carrier, is Hermitian,
fills its Hermitian part, and (for one nonzero Yukawa) the coordinates `φ` are faithful. -/
theorem higgsPhi_model (θ : Fin 10 → ℝ) :
    (∀ φ : Matrix (Fin N) (Fin N) (Quaternion ℝ),
        higgsPhi N (yukawaOfTheta θ) φ ∈ higgsReal N (modelOp θ) ∧
          (higgsPhi N (yukawaOfTheta θ) φ)ᴴ = higgsPhi N (yukawaOfTheta θ) φ) ∧
      (∀ H, H ∈ higgsReal N (modelOp θ) → Hᴴ = H → ∃ φ, higgsPhi N (yukawaOfTheta θ) φ = H) ∧
      ((yukawaOfTheta θ).nu ≠ 0 ∨ (yukawaOfTheta θ).e ≠ 0 ∨ (yukawaOfTheta θ).u ≠ 0 ∨ (yukawaOfTheta θ).d ≠ 0 →
        Function.Injective (higgsPhi N (yukawaOfTheta θ))) := by
  rw [modelOp_eq_diracY]
  exact ⟨fun φ => ⟨higgsPhi_mem _ φ, higgsPhi_conjTranspose _ φ⟩, fun _ hH hS => exists_higgsPhi _ hH hS,
    higgsPhi_injective⟩

end CCM.Fuzzy
