import CCM.Fuzzy.Base

/-!
# Generic facts about even real data: `J`-conjugation, the chiral form, inner fluctuations (link 5)

For an even real datum (`RealEvenData`, `J = U · conj`, `U` unitary):

* `jc A = U conj(A) U⁻¹` is the matrix of `J A J⁻¹`; it is multiplicative and `*`-preserving.
* `form ξ η = ⟨Jξ, Dη⟩` is a bilinear form with `form ξ η = ε · form η ξ` when `ε′ = 1` (`form_symm`). In
  KO-dimension 2 (`ε = −1`) it is **antisymmetric**, which is what makes the chiral (Pfaffian) fermion action
  of Barrett 2024 exist.
* `fluct`: for a self-adjoint odd `ω`, `D + ω + JωJ⁻¹` is again an even real datum with the same `G`, `J` and
  KO signs (needs `ε′ = 1`, `|ε| = 1`, `ε″² = 1`).
* `fluct_orderOne`: if `D` satisfies order zero and order one for `(π, π°)` and `π` is `J`-conjugate to
  `π°`, then for every one-form `ω = Σ π(aᵢ)[D, π(bᵢ)]` the fluctuated operator satisfies order one too.
-/

open Matrix
open scoped Kronecker

namespace CCM.Fuzzy

section ConjM
variable {ι κ μ : Type*}

theorem conjM_mul [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) : conjM (A * B) = conjM A * conjM B := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
theorem conjM_conjM (A : Matrix ι κ ℂ) : conjM (conjM A) = A := by ext; simp
theorem conjM_conjTranspose (A : Matrix ι κ ℂ) : conjM Aᴴ = (conjM A)ᴴ := by ext; simp
theorem conjM_smul (c : ℂ) (A : Matrix ι κ ℂ) : conjM (c • A) = star c • conjM A := by ext; simp
theorem conjM_zero : conjM (0 : Matrix ι κ ℂ) = 0 := by ext; simp
theorem conjM_neg (A : Matrix ι κ ℂ) : conjM (-A) = -conjM A := by ext; simp
theorem transpose_conjTranspose' (A : Matrix ι κ ℂ) : (Aᴴ)ᵀ = conjM A := by ext; simp
end ConjM

namespace RealEvenData
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (X : RealEvenData ι)

theorem U_unit' : X.U * X.Uᴴ = 1 := mul_eq_one_comm.mp X.U_unit

theorem UhU_mul (Z : Matrix ι ι ℂ) : X.Uᴴ * (X.U * Z) = Z := by rw [← Matrix.mul_assoc, X.U_unit, Matrix.one_mul]
theorem UUh_mul (Z : Matrix ι ι ℂ) : X.U * (X.Uᴴ * Z) = Z := by rw [← Matrix.mul_assoc, X.U_unit', Matrix.one_mul]

theorem conjM_U : conjM X.U = X.ε • X.Uᴴ := by
  calc conjM X.U = X.Uᴴ * (X.U * conjM X.U) := (X.UhU_mul _).symm
    _ = X.ε • X.Uᴴ := by rw [X.J_sq, Matrix.mul_smul, Matrix.mul_one]

theorem conjM_Uh : conjM X.Uᴴ = star X.ε • X.U := by
  rw [conjM_conjTranspose, conjM_U, conjTranspose_smul, conjTranspose_conjTranspose]

/-- The matrix of `J A J⁻¹`. -/
def jc (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := X.U * conjM A * X.Uᴴ

theorem jc_mul (A B : Matrix ι ι ℂ) : X.jc (A * B) = X.jc A * X.jc B := by
  simp only [jc, conjM_mul, Matrix.mul_assoc, UhU_mul]

theorem jc_add (A B : Matrix ι ι ℂ) : X.jc (A + B) = X.jc A + X.jc B := by
  simp only [jc, conjM_add, Matrix.mul_add, Matrix.add_mul]

theorem jc_conjTranspose (A : Matrix ι ι ℂ) : X.jc Aᴴ = (X.jc A)ᴴ := by
  simp only [jc, conjTranspose_mul, conjTranspose_conjTranspose, conjM_conjTranspose, Matrix.mul_assoc]

theorem jc_jc (A : Matrix ι ι ℂ) : X.jc (X.jc A) = (X.ε * star X.ε) • A := by
  simp only [jc, conjM_mul, conjM_U, conjM_Uh, conjM_conjM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_assoc, UUh_mul]
  rw [X.U_unit', Matrix.mul_one, mul_comm (star X.ε)]

theorem jc_mul_U (A : Matrix ι ι ℂ) : X.jc A * X.U = X.U * conjM A := by
  simp only [jc, Matrix.mul_assoc, X.U_unit, Matrix.mul_one]

/-- `π = J π° J⁻¹` from `π° = J π J⁻¹`-type relations: if `U conj(A) = B U` then `jc A = B`. -/
theorem jc_eq_of (A B : Matrix ι ι ℂ) (h : X.U * conjM A = B * X.U) : X.jc A = B := by
  rw [jc, h, Matrix.mul_assoc, X.U_unit', Matrix.mul_one]

/-! ### The chiral form -/

/-- `⟨Jξ, Dη⟩`, with `⟨x, y⟩ = Σ conj(xᵢ) yᵢ`. -/
def form (ξ η : ι → ℂ) : ℂ := star (X.U *ᵥ star ξ) ⬝ᵥ (X.D *ᵥ η)

theorem form_eq (ξ η : ι → ℂ) : X.form ξ η = ξ ⬝ᵥ ((X.Uᴴ * X.D) *ᵥ η) := by
  unfold form; rw [star_mulVec]; simp only [Pi.star_def, star_star]; rw [← dotProduct_mulVec, mulVec_mulVec]

theorem transpose_UhD (h' : X.ε' = 1) : (X.Uᴴ * X.D)ᵀ = X.ε • (X.Uᴴ * X.D) := by
  have hDt : X.Dᵀ = conjM X.D := by
    ext i j; rw [transpose_apply, ← congrFun (congrFun X.D_herm j) i]; rfl
  have hJ : X.U * conjM X.D = X.D * X.U := by have := X.J_D; rwa [h', one_smul] at this
  rw [transpose_mul, hDt, transpose_conjTranspose', ← conjM_mul, ← hJ, conjM_mul, conjM_conjM, conjM_U,
    Matrix.smul_mul]

/-- ★ **`⟨Jξ, Dη⟩ = ε ⟨Jη, Dξ⟩`.** In KO-dimension 2 (`ε = −1`) the form is antisymmetric. -/
theorem form_symm (h' : X.ε' = 1) (ξ η : ι → ℂ) : X.form ξ η = X.ε * X.form η ξ := by
  rw [form_eq, form_eq, dotProduct_mulVec, ← mulVec_transpose, transpose_UhD X h', smul_mulVec,
    smul_dotProduct, dotProduct_comm, smul_eq_mul]

/-! ### Inner fluctuations -/

/-- ★ **Inner fluctuation.** For `ω` self-adjoint and odd, `D + ω + JωJ⁻¹` is again an even real datum with the
same grading, real structure and KO signs. -/
def fluct (hε : X.ε * star X.ε = 1) (h' : X.ε' = 1) (h'' : X.ε'' * X.ε'' = 1) (ω : Matrix ι ι ℂ)
    (hω : ωᴴ = ω) (hωG : X.G * ω + ω * X.G = 0) : RealEvenData ι :=
  { X with
    D := X.D + ω + X.jc ω
    D_herm := by rw [conjTranspose_add, conjTranspose_add, X.D_herm, hω, ← jc_conjTranspose, hω]
    odd := by
      have hGU : X.G * X.U = X.ε'' • (X.U * conjM X.G) := by rw [X.J_G, smul_smul, h'', one_smul]
      have hUG : X.Uᴴ * X.G = X.ε'' • (conjM X.G * X.Uᴴ) := by
        have e : conjM X.G * X.Uᴴ = X.ε'' • (X.Uᴴ * X.G) := by
          calc conjM X.G * X.Uᴴ = X.Uᴴ * (X.U * conjM X.G) * X.Uᴴ := by rw [← Matrix.mul_assoc, X.U_unit, Matrix.one_mul]
            _ = X.ε'' • (X.Uᴴ * X.G) := by
              rw [X.J_G, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, X.U_unit',
                Matrix.mul_one]
        rw [e, smul_smul, h'', one_smul]
      have hW : X.G * X.jc ω + X.jc ω * X.G = 0 := by
        calc X.G * X.jc ω + X.jc ω * X.G = X.G * X.U * conjM ω * X.Uᴴ + X.U * conjM ω * (X.Uᴴ * X.G) := by
              simp only [jc, Matrix.mul_assoc]
          _ = X.ε'' • (X.U * conjM (X.G * ω + ω * X.G) * X.Uᴴ) := by
              rw [hGU, hUG, conjM_add, conjM_mul, conjM_mul]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, smul_add,
                Matrix.mul_assoc]
          _ = 0 := by rw [hωG, conjM_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
      calc X.G * (X.D + ω + X.jc ω) + (X.D + ω + X.jc ω) * X.G
          = (X.G * X.D + X.D * X.G) + (X.G * ω + ω * X.G) + (X.G * X.jc ω + X.jc ω * X.G) := by
            simp only [Matrix.mul_add, Matrix.add_mul]; abel
        _ = 0 := by rw [X.odd, hωG, hW, add_zero, add_zero]
    J_D := by
      have e1 : X.U * conjM X.D = X.D * X.U := by have := X.J_D; rwa [h', one_smul] at this
      have hε2 : star X.ε * X.ε = 1 := by rw [mul_comm]; exact hε
      have e2 : X.U * conjM (X.jc ω) = ω * X.U := by
        simp only [jc, conjM_mul, conjM_U, conjM_Uh, conjM_conjM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Matrix.mul_assoc, UUh_mul, hε, hε2, one_smul]
      rw [h', one_smul, conjM_add, conjM_add, Matrix.mul_add, Matrix.mul_add, e1, e2, Matrix.add_mul,
        Matrix.add_mul, jc_mul_U]
      abel }

@[simp] theorem fluct_D (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).D = X.D + ω + X.jc ω := rfl
@[simp] theorem fluct_G (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).G = X.G := rfl
@[simp] theorem fluct_U (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).U = X.U := rfl
@[simp] theorem fluct_ε (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).ε = X.ε := rfl
@[simp] theorem fluct_ε' (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).ε' = X.ε' := rfl
@[simp] theorem fluct_ε'' (hε h' h'' ω hω hωG) : (X.fluct hε h' h'' ω hω hωG).ε'' = X.ε'' := rfl

end RealEvenData

/-! ### Order one survives inner fluctuations -/

section OrderOne
variable {ι α β σ : Type*} [Fintype ι] [DecidableEq ι]

/-- A one-form `Σ π(aᵢ)[D, π(bᵢ)]`. -/
def oneForm (π : α → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (s : Finset σ) (a b : σ → α) : Matrix ι ι ℂ :=
  ∑ i ∈ s, π (a i) * (D * π (b i) - π (b i) * D)

/-- One-forms commute with the opposite action (order zero + order one). -/
theorem oneForm_commute_opp {π : α → Matrix ι ι ℂ} {πo : β → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (h0 : ∀ x y, Commute (π x) (πo y)) (h1 : ∀ x y, Commute (D * π x - π x * D) (πo y))
    (s : Finset σ) (a b : σ → α) (y : β) : Commute (oneForm π D s a b) (πo y) :=
  Commute.sum_left _ _ _ fun i _ => (h0 _ _).mul_left (h1 _ _)

/-- One-forms are odd when `D` is odd and `π` is even. -/
theorem oneForm_odd {π : α → Matrix ι ι ℂ} {D G : Matrix ι ι ℂ} (hD : G * D + D * G = 0)
    (hπ : ∀ x, Commute G (π x)) (s : Finset σ) (a b : σ → α) :
    G * oneForm π D s a b + oneForm π D s a b * G = 0 := by
  rw [oneForm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have ha := (hπ (a i)).eq; have hb := (hπ (b i)).eq
  have e1 : G * (π (b i) * D) = π (b i) * (G * D) := by rw [← Matrix.mul_assoc, hb, Matrix.mul_assoc]
  have hX : G * (D * π (b i) - π (b i) * D) + (D * π (b i) - π (b i) * D) * G = 0 := by
    calc _ = (G * D + D * G) * π (b i) - π (b i) * (G * D + D * G) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, e1, ← hb]
          abel
      _ = 0 := by rw [hD, Matrix.zero_mul, Matrix.mul_zero, sub_zero]
  rw [← Matrix.mul_assoc, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hX, Matrix.mul_zero]

/-- ★ **Order one survives inner fluctuations.** `π x = J π°(t x) J⁻¹` for all `x` makes `JωJ⁻¹` commute with
`π`; order zero and order one make `ω` commute with `π°`. -/
theorem fluct_orderOne (X : RealEvenData ι) {π : α → Matrix ι ι ℂ} {πo : β → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
    (t : α → β) (hJ : ∀ x, π x = X.jc (πo (t x)))
    (h0 : ∀ x y, Commute (π x) (πo y)) (h1 : ∀ x y, Commute (D * π x - π x * D) (πo y))
    (s : Finset σ) (a b : σ → α) (x : α) (y : β) :
    Commute ((D + oneForm π D s a b + X.jc (oneForm π D s a b)) * π x -
        π x * (D + oneForm π D s a b + X.jc (oneForm π D s a b))) (πo y) := by
  set ω := oneForm π D s a b
  have hω : ∀ y, Commute ω (πo y) := oneForm_commute_opp h0 h1 s a b
  have hW : Commute (X.jc ω) (π x) := by
    rw [hJ x]; show X.jc ω * X.jc (πo (t x)) = X.jc (πo (t x)) * X.jc ω
    rw [← X.jc_mul, ← X.jc_mul, (hω (t x)).eq]
  have e : (D + ω + X.jc ω) * π x - π x * (D + ω + X.jc ω) =
      (D * π x - π x * D) + (ω * π x - π x * ω) := by
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hW.eq]; abel
  rw [e]
  exact (h1 x y).add_left (((hω y).mul_left (h0 x y)).sub_left ((h0 x y).mul_left (hω y)))

end OrderOne

end CCM.Fuzzy
