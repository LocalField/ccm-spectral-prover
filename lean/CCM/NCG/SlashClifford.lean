import CCM.NCG.PatiSalamCut
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The slash-gamma Clifford algebras onto the algebra's factors: `Cl(0,5) ↠ C₋`, `Cl(5,0) ↠ C₊`

Chamseddine–Connes–Mukhanov: in dimension 4 the five slash gammas of each sign generate `C₊ ⊕ C₋ = M₂(ℍ) ⊕ M₄(ℂ)`,
the algebra `ACC` that `PatiSalamCut.lean` cuts to `A_F` (Mukhanov note §2(a) and §4 item 1, Brody's 10-18 vote for
Lean infrastructure first).

**The targets are the algebra's factors.** `Cminus` is `ACC`'s `M₄(ℂ)` and `Cplus` its `M₂(ℍ)` (`ACC_eq`).
`[G]` They live in the **algebra**: the slash gammas are `Γ_A ∈ A ⊗ C`, not the fuzzy base's `γ^μ`, which are `D`'s
gammas (Mukhanov note §2(d), the 10-18 fence). So the generators here are chosen fresh, not taken from `gam`.

**`Cl(0,5) → C₋`** (`cliffMinus`; generators square to `−1`): `slashMinus A = i·E_A`, with `E_A` the Pauli products
`σ₁⊗τ₁, σ₂⊗τ₁, σ₃⊗τ₁, 1⊗τ₂, 1⊗τ₃` (index `2a + b`).
* ★ `cliffMinus_surjective`. The image contains `i·1 = −Γ₀Γ₁Γ₂Γ₃Γ₄`, so it is closed under complex scalars; every
  matrix unit is a σ-unit times a τ-unit (`single_eq_uσ_mul_vτ`), and each of those is a short `Γ`-expression.
* ★ `cliffMinusEquiv : Cl(0,5) ≃ₐ[ℝ] M₄(ℂ)` (12-16 review). Injectivity from dimensions: `finrank Cl(Q) = 32` for
  any form on `ℝ⁵` (`finrank_clifford_five`, through `CliffordAlgebra.equivExterior` and the pin's
  `Module.Basis.ExteriorAlgebra`, indexed by `Finset (Fin 5)`), and `finrank_ℝ M₄(ℂ) = 32`. The 12-15 note that the
  pin had no dimension count was wrong: that grep searched for `finrank`, and the count comes from a basis
  (`Mathlib/LinearAlgebra/ExteriorAlgebra/Basis.lean`).
* `cliffMinus_star`: a `*`-hom for Mathlib's Clifford `star` (reverse ∘ involute, `star (ι v) = −ι v`), matching
  CCMu's `(Γ_A)* = κ Γ_A` at `κ = −1` (`slashMinus_conjTranspose`).

**`Cl(5,0) → C₊`, a quotient** (`cliffPlus`; generators square to `+1`): `diag(1, −1)`, `[[0, 1], [1, 0]]` and
`[[0, q], [−q, 0]]` for `q = i, j, k`.
* ★ `cliffPlus_surjective`: `M₂(ℍ)` is a quotient of `Cl(5,0)`, not an isomorphic copy (32 real dimensions against
  16; `[cited]` the standard table gives `Cl(5,0) ≅ M₂(ℍ) ⊕ M₂(ℍ)`, not proved here).
* `cliffPlus_volume`: the volume element `ω = e₀e₁e₂e₃e₄` maps to `−1`. So `cliffPlus` kills `1 + ω` and factors
  through `Cl(5,0)/(1 + ω)`. (`[cited]`: `ω` is central with `ω² = 1`, since `n = 5` is odd; not proved here.)
* `cliffPlus_reverse`: CCMu's adjoint at `κ = +1` is `(Γ_A)* = Γ_A` (`slashPlus_conjTranspose`), and the Clifford
  involution it matches is **reversion**, not Mathlib's `star`. `[VW]` `cliffPlus_star_ne`: with `star` the
  generator `e₀` fails.
-/

namespace Compatibility.NCG

open Matrix
open scoped Quaternion

/-- `C₋`: the `M₄(ℂ)` factor of `ACC`. -/
abbrev Cminus : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- `C₊`: the `M₂(ℍ)` factor of `ACC`. -/
abbrev Cplus : Type := Matrix (Fin 2) (Fin 2) (Quaternion ℝ)

theorem ACC_eq : ACC = (Cplus × Cminus) := rfl

/-! ## §0  Five anticommuting elements give a Clifford square -/

/-- In any `ℝ`-algebra: if `g₀, …, g₄` square to `c` and anticommute, then `(Σ x_A g_A)² = c · Σ x_A²`. -/
theorem sum_smul_sq {B : Type*} [Ring B] [Algebra ℝ B] (g : Fin 5 → B) (c : ℝ)
    (hsq : ∀ A, g A * g A = algebraMap ℝ B c) (hac : ∀ A A', A ≠ A' → g A * g A' = -(g A' * g A))
    (x : Fin 5 → ℝ) : (∑ A, x A • g A) * (∑ A, x A • g A) = algebraMap ℝ B (c * ∑ A, x A * x A) := by
  simp only [Fin.sum_univ_five, add_mul, mul_add, smul_mul_smul_comm, hsq]
  rw [hac 1 0 (by decide), hac 2 0 (by decide), hac 2 1 (by decide), hac 3 0 (by decide), hac 3 1 (by decide),
    hac 3 2 (by decide), hac 4 0 (by decide), hac 4 1 (by decide), hac 4 2 (by decide), hac 4 3 (by decide)]
  simp only [Algebra.algebraMap_eq_smul_one]
  module

/-! ## §1  `Cl(0,5) → C₋` -/

/-- The slash gammas of sign `−`, as elements of the algebra's `M₄(ℂ)`. -/
noncomputable def slashMinus : Fin 5 → Cminus
  | 0 => !![0, 0, 0, Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; Complex.I, 0, 0, 0]
  | 1 => !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, Complex.I, 0, 0; Complex.I, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, -Complex.I, 0]
  | 3 => !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  | 4 => !![Complex.I, 0, 0, 0; 0, -Complex.I, 0, 0; 0, 0, Complex.I, 0; 0, 0, 0, -Complex.I]

local macro "m4c" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  simp [slashMinus, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]))

theorem slashMinus_sq (A : Fin 5) : slashMinus A * slashMinus A = algebraMap ℝ Cminus (-1) := by
  rw [map_neg, map_one]
  fin_cases A <;> m4c

set_option maxHeartbeats 4000000 in
theorem slashMinus_anticomm (A A' : Fin 5) (h : A ≠ A') :
    slashMinus A * slashMinus A' = -(slashMinus A' * slashMinus A) := by
  fin_cases A <;> fin_cases A' <;> first | exact absurd rfl h | m4c

/-- The quadratic form of `Cl(0,5)`: `−Σ x_A²`. -/
abbrev Qminus : QuadraticForm ℝ (Fin 5 → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin 5 => (-1 : ℝ)

noncomputable def slashMinusL : (Fin 5 → ℝ) →ₗ[ℝ] Cminus := Fintype.linearCombination ℝ slashMinus

theorem slashMinusL_sq (x : Fin 5 → ℝ) : slashMinusL x * slashMinusL x = algebraMap ℝ Cminus (Qminus x) := by
  rw [slashMinusL, Fintype.linearCombination_apply, sum_smul_sq slashMinus (-1) slashMinus_sq slashMinus_anticomm,
    QuadraticMap.weightedSumSquares_apply]
  simp [Finset.mul_sum]

/-- `Cl(0,5) → C₋`, by the universal property. -/
noncomputable def cliffMinus : CliffordAlgebra Qminus →ₐ[ℝ] Cminus :=
  CliffordAlgebra.lift Qminus ⟨slashMinusL, slashMinusL_sq⟩

theorem cliffMinus_ι (A : Fin 5) : cliffMinus (CliffordAlgebra.ι Qminus (Pi.single A 1)) = slashMinus A := by
  rw [cliffMinus, CliffordAlgebra.lift_ι_apply]
  show slashMinusL (Pi.single A 1) = slashMinus A
  rw [slashMinusL, Fintype.linearCombination_apply_single, one_smul]

/-- The σ-units `e_{ac} ⊗ 1` and τ-units `1 ⊗ e_{bd}`. -/
def uσ : Fin 2 → Fin 2 → Cminus
  | 0, 0 => !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1, 1 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | 0, 1 => !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1, 0 => !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 1, 0, 0]

def vτ : Fin 2 → Fin 2 → Cminus
  | 0, 0 => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0]
  | 1, 1 => !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | 0, 1 => !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  | 1, 0 => !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- Every matrix unit is a σ-unit times a τ-unit. -/
theorem single_eq_uσ_mul_vτ (a b c d : Fin 2) :
    single (⟨2 * a.val + b.val, by omega⟩ : Fin 4) ⟨2 * c.val + d.val, by omega⟩ (1 : ℂ) = uσ a c * vτ b d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [uσ, vτ, Matrix.mul_apply, Fin.sum_univ_four])

theorem uσ_eq (a c : Fin 2) : uσ a c =
    match a, c with
    | 0, 0 => (1 / 2 : ℂ) • (1 + Complex.I • (slashMinus 0 * slashMinus 1))
    | 1, 1 => (1 / 2 : ℂ) • (1 - Complex.I • (slashMinus 0 * slashMinus 1))
    | 0, 1 => (1 / 2 : ℂ) • (Complex.I • (slashMinus 1 * slashMinus 2) + slashMinus 0 * slashMinus 2)
    | 1, 0 => (1 / 2 : ℂ) • (Complex.I • (slashMinus 1 * slashMinus 2) - slashMinus 0 * slashMinus 2) := by
  fin_cases a <;> fin_cases c <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [uσ, slashMinus] <;> ring_nf)

theorem vτ_eq (b d : Fin 2) : vτ b d =
    match b, d with
    | 0, 0 => (1 / 2 : ℂ) • (1 - Complex.I • slashMinus 4)
    | 1, 1 => (1 / 2 : ℂ) • (1 + Complex.I • slashMinus 4)
    | 0, 1 => (1 / 2 : ℂ) • (Complex.I • (slashMinus 3 * slashMinus 4) + slashMinus 3)
    | 1, 0 => (1 / 2 : ℂ) • (Complex.I • (slashMinus 3 * slashMinus 4) - slashMinus 3) := by
  fin_cases b <;> fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [vτ, slashMinus] <;> ring_nf)

theorem I_one_eq : Complex.I • (1 : Cminus) =
    -(slashMinus 0 * slashMinus 1 * slashMinus 2 * slashMinus 3 * slashMinus 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slashMinus]

/-- ★ **`Cl(0,5)` maps onto the algebra's `M₄(ℂ)`.** -/
theorem cliffMinus_surjective : Function.Surjective cliffMinus := by
  set S := cliffMinus.range
  have hΓ : ∀ A, slashMinus A ∈ S := fun A => ⟨_, cliffMinus_ι A⟩
  have hI : Complex.I • (1 : Cminus) ∈ S := by
    rw [I_one_eq]
    exact S.neg_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (hΓ 0) (hΓ 1)) (hΓ 2)) (hΓ 3)) (hΓ 4))
  have hC : ∀ (z : ℂ) {M : Cminus}, M ∈ S → z • M ∈ S := by
    intro z M hM
    have e : z • M = z.re • M + z.im • ((Complex.I • (1 : Cminus)) * M) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [Complex.real_smul, Complex.real_smul]
      nth_rewrite 1 [← Complex.re_add_im z]
      ring
    rw [e]
    exact S.add_mem (S.smul_mem hM _) (S.smul_mem (S.mul_mem hI hM) _)
  have hu : ∀ a c, uσ a c ∈ S := by
    intro a c
    rw [uσ_eq]
    fin_cases a <;> fin_cases c <;> simp only <;>
      refine hC _ ?_ <;>
      first
      | exact S.add_mem S.one_mem (hC _ (S.mul_mem (hΓ 0) (hΓ 1)))
      | exact S.sub_mem S.one_mem (hC _ (S.mul_mem (hΓ 0) (hΓ 1)))
      | exact S.add_mem (hC _ (S.mul_mem (hΓ 1) (hΓ 2))) (S.mul_mem (hΓ 0) (hΓ 2))
      | exact S.sub_mem (hC _ (S.mul_mem (hΓ 1) (hΓ 2))) (S.mul_mem (hΓ 0) (hΓ 2))
  have hv : ∀ b d, vτ b d ∈ S := by
    intro b d
    rw [vτ_eq]
    fin_cases b <;> fin_cases d <;> simp only <;>
      refine hC _ ?_ <;>
      first
      | exact S.sub_mem S.one_mem (hC _ (hΓ 4))
      | exact S.add_mem S.one_mem (hC _ (hΓ 4))
      | exact S.add_mem (hC _ (S.mul_mem (hΓ 3) (hΓ 4))) (hΓ 3)
      | exact S.sub_mem (hC _ (S.mul_mem (hΓ 3) (hΓ 4))) (hΓ 3)
  have hsingle : ∀ k l : Fin 4, single k l (1 : ℂ) ∈ S := by
    intro k l
    obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, k = ⟨2 * a.val + b.val, by omega⟩ :=
      ⟨⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩, Fin.ext (by simp; omega)⟩
    obtain ⟨c, d, rfl⟩ : ∃ c d : Fin 2, l = ⟨2 * c.val + d.val, by omega⟩ :=
      ⟨⟨l.val / 2, by omega⟩, ⟨l.val % 2, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [single_eq_uσ_mul_vτ]
    exact S.mul_mem (hu a c) (hv b d)
  intro M
  have hM : M ∈ S := by
    rw [matrix_eq_sum_single M]
    refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
    have e : single i j (M i j) = M i j • single i j (1 : ℂ) := by
      ext k l
      simp [Matrix.single_apply]
    rw [e]
    exact hC _ (hsingle i j)
  exact hM

/-! ## §1b  Injectivity by dimension, and the adjoint at `κ = −1` -/

theorem finrank_exterior_five : Module.finrank ℝ (ExteriorAlgebra ℝ (Fin 5 → ℝ)) = 32 := by
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 5)).ExteriorAlgebra]
  simp [Fintype.card_finset]

instance finiteDimensional_exterior_five : FiniteDimensional ℝ (ExteriorAlgebra ℝ (Fin 5 → ℝ)) :=
  Module.Finite.of_basis (Pi.basisFun ℝ (Fin 5)).ExteriorAlgebra

/-- Every Clifford algebra on `ℝ⁵` has real dimension `2⁵ = 32`. -/
theorem finrank_clifford_five (Q : QuadraticForm ℝ (Fin 5 → ℝ)) :
    Module.finrank ℝ (CliffordAlgebra Q) = 32 := by
  rw [(CliffordAlgebra.equivExterior Q).finrank_eq, finrank_exterior_five]

instance finiteDimensional_clifford_five (Q : QuadraticForm ℝ (Fin 5 → ℝ)) :
    FiniteDimensional ℝ (CliffordAlgebra Q) :=
  LinearEquiv.finiteDimensional (CliffordAlgebra.equivExterior Q).symm

/-- `finrank_ℝ M₄(ℂ) = 32`. The `have` bridges the `Module ℝ ℂ` instance path (`RangeDimension.lean`, `[G]`). -/
theorem finrank_Cminus : Module.finrank ℝ Cminus = 32 := by
  have h : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  rw [Module.finrank_matrix]
  simp only [Fintype.card_fin, h]

theorem cliffMinus_injective : Function.Injective cliffMinus := by
  haveI : Module.Finite ℝ ℂ := Complex.instFiniteDimensionalReal
  haveI : Module.Finite ℝ Cminus := Module.Finite.matrix
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((finrank_clifford_five Qminus).trans finrank_Cminus.symm) (f := cliffMinus.toLinearMap)).mpr
    cliffMinus_surjective

/-- ★ **`Cl(0,5) ≅ M₄(ℂ)`**, the algebra's `C₋`. -/
noncomputable def cliffMinusEquiv : CliffordAlgebra Qminus ≃ₐ[ℝ] Cminus :=
  AlgEquiv.ofBijective cliffMinus ⟨cliffMinus_injective, cliffMinus_surjective⟩

/-- CCMu's `(Γ_A)* = κ Γ_A` at `κ = −1`: the generators are skew-adjoint. -/
theorem slashMinus_conjTranspose (A : Fin 5) : (slashMinus A)ᴴ = -slashMinus A := by
  fin_cases A <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [slashMinus, Matrix.conjTranspose_apply])

/-- `cliffMinus` is a `*`-hom for Mathlib's Clifford `star`. -/
theorem cliffMinus_star (x : CliffordAlgebra Qminus) : cliffMinus (star x) = (cliffMinus x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.star_algebraMap, AlgHom.commutes, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_conjTranspose]
    congr 1; ext i; simp [Pi.star_apply]
  | ι v =>
    rw [CliffordAlgebra.star_ι, map_neg, cliffMinus, CliffordAlgebra.lift_ι_apply]
    show -slashMinusL v = (slashMinusL v)ᴴ
    simp [slashMinusL, Fintype.linearCombination_apply, Matrix.conjTranspose_sum, slashMinus_conjTranspose,
      Finset.sum_neg_distrib]
  | mul a b ha hb => rw [StarMul.star_mul, map_mul, map_mul, ha, hb, Matrix.conjTranspose_mul]
  | add a b ha hb => rw [star_add, map_add, map_add, ha, hb, Matrix.conjTranspose_add]

/-! ## §2  `Cl(5,0) → C₊`, a quotient -/

def qtI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def qtJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def qtK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

/-- The slash gammas of sign `+`, as elements of the algebra's `M₂(ℍ)`. -/
def slashPlus : Fin 5 → Cplus
  | 0 => !![1, 0; 0, -1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, qtI; -qtI, 0]
  | 3 => !![0, qtJ; -qtJ, 0]
  | 4 => !![0, qtK; -qtK, 0]

local macro "m2h" : tactic => `(tactic| (refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
  (simp [slashPlus, qtI, qtJ, qtK, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]; try (ext <;> simp))))

theorem slashPlus_sq (A : Fin 5) : slashPlus A * slashPlus A = algebraMap ℝ Cplus 1 := by
  rw [map_one]
  fin_cases A <;> m2h

set_option maxHeartbeats 4000000 in
theorem slashPlus_anticomm (A A' : Fin 5) (h : A ≠ A') :
    slashPlus A * slashPlus A' = -(slashPlus A' * slashPlus A) := by
  fin_cases A <;> fin_cases A' <;> first | exact absurd rfl h | m2h

/-- The quadratic form of `Cl(5,0)`: `Σ x_A²`. -/
abbrev Qplus : QuadraticForm ℝ (Fin 5 → ℝ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin 5 => (1 : ℝ)

noncomputable def slashPlusL : (Fin 5 → ℝ) →ₗ[ℝ] Cplus := Fintype.linearCombination ℝ slashPlus

theorem slashPlusL_sq (x : Fin 5 → ℝ) : slashPlusL x * slashPlusL x = algebraMap ℝ Cplus (Qplus x) := by
  rw [slashPlusL, Fintype.linearCombination_apply, sum_smul_sq slashPlus 1 slashPlus_sq slashPlus_anticomm,
    QuadraticMap.weightedSumSquares_apply]
  simp

/-- `Cl(5,0) → C₊`, by the universal property. -/
noncomputable def cliffPlus : CliffordAlgebra Qplus →ₐ[ℝ] Cplus :=
  CliffordAlgebra.lift Qplus ⟨slashPlusL, slashPlusL_sq⟩

theorem cliffPlus_ι (A : Fin 5) : cliffPlus (CliffordAlgebra.ι Qplus (Pi.single A 1)) = slashPlus A := by
  rw [cliffPlus, CliffordAlgebra.lift_ι_apply]
  show slashPlusL (Pi.single A 1) = slashPlus A
  rw [slashPlusL, Fintype.linearCombination_apply_single, one_smul]

theorem qt_one_eq :
    qtI • (1 : Cplus) = -(slashPlus 1 * slashPlus 2 * slashPlus 0) ∧
      qtJ • (1 : Cplus) = -(slashPlus 1 * slashPlus 3 * slashPlus 0) ∧
      qtK • (1 : Cplus) = -(slashPlus 1 * slashPlus 4 * slashPlus 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> m2h

theorem single_plus_eq :
    single (0 : Fin 2) (0 : Fin 2) (1 : Quaternion ℝ) = (1 / 2 : ℝ) • (1 + slashPlus 0) ∧
      single (1 : Fin 2) (1 : Fin 2) (1 : Quaternion ℝ) = (1 / 2 : ℝ) • (1 - slashPlus 0) ∧
      single (0 : Fin 2) (1 : Fin 2) (1 : Quaternion ℝ) = ((1 / 2 : ℝ) • (1 + slashPlus 0)) * slashPlus 1 ∧
      single (1 : Fin 2) (0 : Fin 2) (1 : Quaternion ℝ) = slashPlus 1 * ((1 / 2 : ℝ) • (1 + slashPlus 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      (simp [slashPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply];
        try (ext <;> simp <;> norm_num)))

/-- ★ **`M₂(ℍ)` is a quotient of `Cl(5,0)`.** -/
theorem cliffPlus_surjective : Function.Surjective cliffPlus := by
  set S := cliffPlus.range
  have hΓ : ∀ A, slashPlus A ∈ S := fun A => ⟨_, cliffPlus_ι A⟩
  obtain ⟨hI, hJ, hK⟩ := qt_one_eq
  have hq : ∀ q : Quaternion ℝ, q • (1 : Cplus) ∈ S := by
    intro q
    have e : q • (1 : Cplus) = q.re • (1 : Cplus) + q.imI • (qtI • (1 : Cplus)) + q.imJ • (qtJ • (1 : Cplus)) +
        q.imK • (qtK • (1 : Cplus)) := by
      refine Matrix.ext fun i j => ?_
      fin_cases i <;> fin_cases j <;> (simp [qtI, qtJ, qtK]; try (ext <;> simp))
    have m3 : ∀ X Y Z : Cplus, X ∈ S → Y ∈ S → Z ∈ S → -(X * Y * Z) ∈ S :=
      fun X Y Z hX hY hZ => S.neg_mem (S.mul_mem (S.mul_mem hX hY) hZ)
    rw [e]
    refine S.add_mem (S.add_mem (S.add_mem (S.smul_mem S.one_mem _) (S.smul_mem ?_ _)) (S.smul_mem ?_ _))
      (S.smul_mem ?_ _)
    · rw [hI]; exact m3 _ _ _ (hΓ 1) (hΓ 2) (hΓ 0)
    · rw [hJ]; exact m3 _ _ _ (hΓ 1) (hΓ 3) (hΓ 0)
    · rw [hK]; exact m3 _ _ _ (hΓ 1) (hΓ 4) (hΓ 0)
  obtain ⟨e00, e11, e01, e10⟩ := single_plus_eq
  have hE00 : (1 / 2 : ℝ) • (1 + slashPlus 0) ∈ S := S.smul_mem (S.add_mem S.one_mem (hΓ 0)) _
  have hsingle : ∀ k l : Fin 2, single k l (1 : Quaternion ℝ) ∈ S := by
    intro k l
    fin_cases k <;> fin_cases l
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, e00]; exact hE00
    · rw [show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, e01]
      exact S.mul_mem hE00 (hΓ 1)
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, show ((⟨0, by omega⟩ : Fin 2)) = 0 from rfl, e10]
      exact S.mul_mem (hΓ 1) hE00
    · rw [show ((⟨1, by omega⟩ : Fin 2)) = 1 from rfl, e11]
      exact S.smul_mem (S.sub_mem S.one_mem (hΓ 0)) _
  intro M
  have hM : M ∈ S := by
    rw [matrix_eq_sum_single M]
    refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
    have e : single i j (M i j) = (M i j • (1 : Cplus)) * single i j (1 : Quaternion ℝ) := by
      refine Matrix.ext fun k l => ?_
      simp only [Matrix.single_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two]
      fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j <;> simp
    rw [e]
    exact S.mul_mem (hq _) (hsingle i j)
  exact hM

/-- The volume element `ω = e₀e₁e₂e₃e₄` maps to `−1`: `cliffPlus` kills `1 + ω`. -/
theorem cliffPlus_volume :
    cliffPlus (CliffordAlgebra.ι Qplus (Pi.single 0 1) * CliffordAlgebra.ι Qplus (Pi.single 1 1) *
      CliffordAlgebra.ι Qplus (Pi.single 2 1) * CliffordAlgebra.ι Qplus (Pi.single 3 1) *
      CliffordAlgebra.ι Qplus (Pi.single 4 1)) = -1 := by
  simp only [map_mul, cliffPlus_ι]
  m2h

/-! ## §3  The adjoint at `κ = +1` is reversion -/

/-- CCMu's `(Γ_A)* = κ Γ_A` at `κ = +1`: the generators are self-adjoint (quaternionic conjugate transpose). -/
theorem slashPlus_conjTranspose (A : Fin 5) : (slashPlus A)ᴴ = slashPlus A := by
  fin_cases A <;> (refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
    (simp [slashPlus, qtI, qtJ, qtK, Matrix.conjTranspose_apply]; try (ext <;> simp)))

/-- A real multiple of a self-adjoint `M₂(ℍ)` matrix is self-adjoint. Entrywise, because `StarModule ℝ ℍ` does not
synthesize under this stack's `Module ℝ _` instance path (`RangeDimension.lean`, `[G]`). -/
theorem conjTranspose_real_smul_of_self (r : ℝ) {M : Cplus} (h : Mᴴ = M) : (r • M)ᴴ = r • M := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  rw [conjTranspose_apply] at this
  rw [conjTranspose_apply, smul_apply, smul_apply, ← this]
  ext <;> simp

/-- `cliffPlus` intertwines **reversion** with the conjugate transpose. -/
theorem cliffPlus_reverse (x : CliffordAlgebra Qplus) :
    cliffPlus (CliffordAlgebra.reverse x) = (cliffPlus x)ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.reverse.commutes, AlgHom.commutes]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply, Matrix.conjTranspose_apply]
  | ι v =>
    rw [CliffordAlgebra.reverse_ι, cliffPlus, CliffordAlgebra.lift_ι_apply]
    show slashPlusL v = (slashPlusL v)ᴴ
    simp only [slashPlusL, Fintype.linearCombination_apply, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun A _ => (conjTranspose_real_smul_of_self _ (slashPlus_conjTranspose A)).symm
  | mul a b ha hb => rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, ha, hb, Matrix.conjTranspose_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, Matrix.conjTranspose_add]

/-- `[VW]` Mathlib's Clifford `star` is **not** CCMu's adjoint at `κ = +1`: it fails on `e₀`. -/
theorem cliffPlus_star_ne :
    cliffPlus (star (CliffordAlgebra.ι Qplus (Pi.single 0 1))) ≠
      (cliffPlus (CliffordAlgebra.ι Qplus (Pi.single 0 1)))ᴴ := by
  rw [CliffordAlgebra.star_ι, map_neg, cliffPlus_ι, slashPlus_conjTranspose]
  intro h
  have := congrFun (congrFun h 0) 0
  simp [slashPlus] at this
  have h' := congrArg QuaternionAlgebra.re this
  simp only [Quaternion.re_neg, Quaternion.re_one] at h'
  norm_num at h'

end Compatibility.NCG
