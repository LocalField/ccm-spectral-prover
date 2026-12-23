import CCM.NCG.OrderOne
import CCM.NCG.WeakColour
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! # Grading — `γ_F`, oddness of `D`, and `[γ_F, D²] = 0`

`OrderOne.lean` states `IsOrderOne` for an unconstrained `D : HFBlock →ₗ[ℝ] HFBlock`. This file adds the
grading `γ_F` and the condition that `D` is odd for it. `Commute γ_F (D * D)` then makes `D²`
block-diagonal with respect to chirality.

**Convention** (`SpinorBimodule.lean` §1): on `HFBlock = M₄(ℂ)` the **row** index is weak/chirality
`(↑_L, ↓_L, ↑_R, ↓_R)` and the **column** index is lepton+colour `(ℓ, r, g, b)`. Left multiplication
acts on rows. So the chirality grading is left multiplication by `diag(1, 1, −1, −1)` — it must act
on the row index, never the column one.

**Non-vacuity, in both directions (§4).** `IsOddWrtGammaF` holds for a Yukawa-shaped `D`
(off-diagonal in chirality, which is what couples `L` to `R`) and fails for the identity.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The grading operator -/

/-- The chirality matrix `diag(1, 1, −1, −1)`: `+1` on the two left-handed rows `(↑_L, ↓_L)`,
`−1` on the two right-handed rows `(↑_R, ↓_R)`. -/
noncomputable def chiralityMatrix : HFBlock :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- `γ² = 1` at the matrix level. -/
theorem chiralityMatrix_mul_self : chiralityMatrix * chiralityMatrix = 1 := by
  rw [chiralityMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- **`γ_F`** — the chirality grading on `H_F`, acting on the **row** (weak/chirality) index by
left multiplication. Acting on the column index instead would grade colour. -/
noncomputable def gammaF : HFBlock →ₗ[ℝ] HFBlock := L (R := ℝ) chiralityMatrix

/-- **`γ_F² = 1`** — the grading is an involution, so `H_F = H⁺ ⊕ H⁻` really is a `ℤ/2`-grading. -/
theorem gammaF_mul_self : gammaF * gammaF = 1 := by
  refine LinearMap.ext fun x => ?_
  show chiralityMatrix * (chiralityMatrix * x) = x
  rw [← Matrix.mul_assoc, chiralityMatrix_mul_self, Matrix.one_mul]

/-! ## §2  Oddness -/

/-- **`D` is odd with respect to the grading**: the *anti*commutator with `γ_F` vanishes,
`γ_F D + D γ_F = 0`.

Stated as a vanishing anticommutator rather than `γ_F D = −D γ_F` so that it reads as the parallel
of `IsOrderOne`'s vanishing double *commutator* — same shape, opposite sign. -/
def IsOddWrtGammaF (D : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  gammaF * D + D * gammaF = 0

/-- The equivalent one-sided form, which is what the proofs actually consume. -/
theorem isOddWrtGammaF_iff (D : HFBlock →ₗ[ℝ] HFBlock) :
    IsOddWrtGammaF D ↔ gammaF * D = -(D * gammaF) := by
  rw [IsOddWrtGammaF, add_eq_zero_iff_eq_neg]

/-! ## §3  `D²` is even -/

/-- **`[γ_F, D²] = 0`.** An odd `D` has an *even* square, so `D²` preserves the chirality
decomposition `H_F = H⁺ ⊕ H⁻`. The two sign flips
cancel. -/
theorem commute_gammaF_sq (D : HFBlock →ₗ[ℝ] HFBlock) (h : IsOddWrtGammaF D) :
    Commute gammaF (D * D) := by
  have h' : gammaF * D = -(D * gammaF) := (isOddWrtGammaF_iff D).mp h
  -- pointwise: composition in `Module.End` is definitionally associative, so the whole content is
  -- the two sign flips cancelling.
  have e1 : ∀ y : HFBlock, gammaF (D y) = -(D (gammaF y)) := by
    intro y
    have := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f y) h'
    simpa using this
  show gammaF * (D * D) = (D * D) * gammaF
  refine LinearMap.ext fun x => ?_
  show gammaF (D (D x)) = D (D (gammaF x))
  rw [e1, e1, map_neg]
  exact neg_neg _

/-- Consequently every even power is even. -/
theorem commute_gammaF_sq_pow (D : HFBlock →ₗ[ℝ] HFBlock) (h : IsOddWrtGammaF D) (k : ℕ) :
    Commute gammaF ((D * D) ^ k) :=
  (commute_gammaF_sq D h).pow_right k

/-! ## §4  Non-vacuity, both directions -/

/-- A Yukawa-shaped block: the matrix unit coupling row `↑_L` to column index `2`. Off-diagonal in
chirality, which is exactly what a Yukawa term is. -/
noncomputable def yukawaBlock : HFBlock := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- `γ Y = Y` and `Y γ = −Y`, so the anticommutator vanishes at the matrix level. -/
theorem chirality_anticommute_yukawa :
    chiralityMatrix * yukawaBlock + yukawaBlock * chiralityMatrix = 0 := by
  rw [chiralityMatrix, yukawaBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp

/-- **`IsOddWrtGammaF` is inhabited** — left multiplication by the Yukawa block is odd. -/
theorem isOddWrtGammaF_yukawa : IsOddWrtGammaF (L (R := ℝ) yukawaBlock) := by
  show gammaF * _ + _ * gammaF = 0
  ext x
  simp only [gammaF, L, LinearMap.add_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.zero_apply, ← Matrix.mul_assoc, ← Matrix.add_mul]
  rw [chirality_anticommute_yukawa, Matrix.zero_mul]

/-- **`IsOddWrtGammaF` is not free** — the identity is *not* odd. -/
theorem not_isOddWrtGammaF_one : ¬ IsOddWrtGammaF (1 : HFBlock →ₗ[ℝ] HFBlock) := by
  intro h
  -- evaluating the anticommutator at `x = 1` gives `2γ = 0`, and `γ ≠ 0` at entry `(0,0)`
  have h1 : chiralityMatrix + chiralityMatrix = (0 : HFBlock) := by
    have hx := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f (1 : HFBlock)) h
    simpa [gammaF, L] using hx
  have h00 := congrFun (congrFun h1 0) 0
  simp [chiralityMatrix] at h00

/-! ### §4a  A witness with `D² ≠ 0`

`yukawaBlock` is `E₀₂`, so `yukawaBlock² = 0` and hence `L(yukawaBlock)² = 0`. That is enough for §4,
which only shows that `IsOddWrtGammaF` holds for something. Where a Hamiltonian is built from `D²`, a
witness with `D² = 0` gives `H = 0` and the tracial Gibbs state, for every `β`. `yukawaBlockSym` is odd
with `D² ≠ 0`. -/

/-- A **nondegenerate** Yukawa block, `E₀₂ + E₂₀`. Hermitian, still off-diagonal in chirality (so
still odd), and its square is `E₀₀ + E₂₂` — nonzero, and not a scalar. -/
noncomputable def yukawaBlockSym : HFBlock := !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

theorem chirality_anticommute_yukawaSym :
    chiralityMatrix * yukawaBlockSym + yukawaBlockSym * chiralityMatrix = 0 := by
  rw [chiralityMatrix, yukawaBlockSym]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- `(E₀₂ + E₂₀)² = E₀₀ + E₂₂`. -/
theorem yukawaBlockSym_sq :
    yukawaBlockSym * yukawaBlockSym = !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0] := by
  rw [yukawaBlockSym]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- **`D² ≠ 0`** for the second witness. -/
theorem yukawaBlockSym_sq_ne_zero : yukawaBlockSym * yukawaBlockSym ≠ 0 := by
  rw [yukawaBlockSym_sq]
  intro hc
  have := congrFun (congrFun hc 0) 0
  simp at this

/-- And it is not a *scalar* either — entry `(1,1)` of the square is `0` while entry `(0,0)` is `1`.
A scalar `D²` would make the Gibbs state maximally mixed on the block. -/
theorem yukawaBlockSym_sq_not_scalar (c : ℂ) :
    yukawaBlockSym * yukawaBlockSym ≠ c • (1 : HFBlock) := by
  rw [yukawaBlockSym_sq]
  intro hc
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  simp at h00 h11
  exact absurd (h00.trans h11.symm) one_ne_zero

/-- The nondegenerate block is odd too. -/
theorem isOddWrtGammaF_yukawaSym : IsOddWrtGammaF (L (R := ℝ) yukawaBlockSym) := by
  show gammaF * _ + _ * gammaF = 0
  ext x
  simp only [gammaF, L, LinearMap.add_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.zero_apply, ← Matrix.mul_assoc, ← Matrix.add_mul]
  rw [chirality_anticommute_yukawaSym, Matrix.zero_mul]

/-- `yukawaBlockSym` is Hermitian, so it is a legitimate self-adjoint Dirac candidate. -/
theorem yukawaBlockSym_isHermitian : _root_.Matrix.IsHermitian yukawaBlockSym := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yukawaBlockSym, Matrix.conjTranspose_apply]

/-! ## §5  Evenness

A spectral triple is **even** when the grading commutes with the algebra action. On a *bimodule*
that question splits in two, and the two halves are not the same kind of statement:

| | statement | content |
|---|---|---|
| right action | `Commute γ_F (bimodR π' b)` | **none** — `γ_F` is a left multiplication, `bimodR` a right one, so this is associativity. |
| left action | `Commute γ_F (bimodL π a)` | **real** — holds iff `γ` commutes with `π a` as matrices, i.e. iff the embedding is block-diagonal in chirality | -/

/-- **The right action.** The grading commutes with the *right* action for **every** `π'` and every
`b` — because `γ_F` acts on the left. It constrains nothing. -/
theorem commute_gammaF_bimodR (π' : AFinite →ₐ[ℝ] HFBlock) (b : AFinite) :
    Commute gammaF (bimodR π' b) :=
  LinearMap.ext fun x => by
    show chiralityMatrix * (x * π' b) = (chiralityMatrix * x) * π' b
    rw [Matrix.mul_assoc]

/-! ### The left action -/

/-- `γ` commutes with every weak-index matrix: `weakMat` is block-diagonal with respect to the
`{↑_L, ↓_L} / {↑_R, ↓_R}` split, and `γ` is a scalar on each block. Physically, the weak group does
not mix chirality — which is exactly why the triple is even. -/
theorem chirality_commute_weakMat (lam : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    chiralityMatrix * weakMat lam q = weakMat lam q * chiralityMatrix := by
  rw [chiralityMatrix, weakMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Evenness for the weak embedding** — `[γ_F, π_weak(a)] = 0`, so `(A_F, H_F, D_F, γ_F)` is an
*even* spectral triple on the weak leg. Unlike `commute_gammaF_bimodR` this is a genuine condition:
it is exactly the statement that `π_weak` does not mix left- and right-handed rows. -/
theorem commute_gammaF_bimodL_piWeak (a : AFinite) :
    Commute gammaF (bimodL piWeak a) :=
  LinearMap.ext fun x => by
    show chiralityMatrix * (piWeak a * x) = piWeak a * (chiralityMatrix * x)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    exact chirality_commute_weakMat _ _

/-- **Evenness is not free.** A left multiplication that *fails* to commute with `γ_F` — the
Yukawa block, which anticommutes with it and is nonzero. So `commute_gammaF_bimodL_piWeak` says
something about `π_weak`; it is not a theorem about all left actions. -/
theorem not_commute_gammaF_yukawa : ¬ Commute gammaF (L (R := ℝ) yukawaBlock) := by
  intro hc
  -- `γ Y = Y γ` from commuting, `γ Y = −Y γ` from oddness ⟹ `2 (Y γ) = 0` ⟹ `Y γ = 0`
  have hcm : chiralityMatrix * yukawaBlock = yukawaBlock * chiralityMatrix := by
    have := congrArg (fun f : HFBlock →ₗ[ℝ] HFBlock => f (1 : HFBlock)) hc
    simpa [gammaF, L] using this
  have hanti := chirality_anticommute_yukawa
  rw [hcm] at hanti
  -- now `Y γ + Y γ = 0`, and entry `(0,2)` of `Y γ` is `−1`
  have h02 := congrFun (congrFun hanti 0) 2
  simp [yukawaBlock, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_succ] at h02

/-! ## §6  `γ_F` is self-adjoint (matrix level)

For the Frobenius inner product `(L_X)† = L_{Xᴴ}`, so self-adjointness of `γ_F` as an operator reduces to
`chiralityMatrix` being Hermitian, which is what is proved here. -/

/-- `γ† = γ`. -/
theorem chiralityMatrix_isHermitian : _root_.Matrix.IsHermitian chiralityMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralityMatrix, Matrix.conjTranspose_apply]

/-! ## §7  Oddness for a two-sided `D` — it constrains the LEFT leg only

`orderOne_bracket_twoSided` computes the order-one double bracket in closed form for
`D : x ↦ d₁ * x * d₂`. This is the oddness analogue, and the two turn out to constrain **different
legs**, which is what makes them independent constraints on `D` rather than two names for one.

* **order-one** (`isOrderOne_twoSided_iff`): `⁅d₁, π a⁆ = 0 ∀a` **or** `⁅π' b, d₂⁆ = 0 ∀b` —
  *either* leg may carry it.
* **oddness** (below): the **left** leg anticommutes with `γ`, or `d₂ = 0` (i.e. `D = 0`).

The asymmetry has the same source as everything else in this file: `γ_F` acts on the left, so it
can only see `d₁`.

The right leg is free only *of oddness*. Self-adjointness
constrains **both** legs — `RealStructure` §6 proves `L X` and `R_op Y` are each self-adjoint
exactly when `X`, `Y` are Hermitian. See `RealStructure` §6a. -/

/-- **The `γ_F`-anticommutator of a two-sided `D`, in closed form.** Exactly parallel to
`orderOne_bracket_twoSided`, and proved the same way. -/
theorem gammaF_anticomm_twoSided (d₁ d₂ : HFBlock) :
    gammaF * LinearMap.mulLeftRight ℝ (d₁, d₂) + LinearMap.mulLeftRight ℝ (d₁, d₂) * gammaF
      = LinearMap.mulLeftRight ℝ (chiralityMatrix * d₁ + d₁ * chiralityMatrix, d₂) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.mulLeftRight_apply,
    gammaF, L, LinearMap.mulLeft_apply]
  noncomm_ring

/-- **Oddness for a two-sided `D`, in closed form.** It holds exactly when the *left* leg
anticommutes with `γ`, or the operator is degenerate (`d₂ = 0`). The proof uses
`mulLeftRight_eq_zero_iff`, as `isOrderOne_twoSided_iff` does. -/
theorem isOddWrtGammaF_twoSided_iff (d₁ d₂ : HFBlock) :
    IsOddWrtGammaF (LinearMap.mulLeftRight ℝ (d₁, d₂)) ↔
      chiralityMatrix * d₁ + d₁ * chiralityMatrix = 0 ∨ d₂ = 0 := by
  rw [IsOddWrtGammaF, gammaF_anticomm_twoSided, mulLeftRight_eq_zero_iff]

/-- The direction a construction uses: an anticommuting left leg makes the whole two-sided operator
odd, **whatever the right leg is**. -/
theorem isOddWrtGammaF_twoSided_of_left (d₁ d₂ : HFBlock)
    (h : chiralityMatrix * d₁ + d₁ * chiralityMatrix = 0) :
    IsOddWrtGammaF (LinearMap.mulLeftRight ℝ (d₁, d₂)) :=
  (isOddWrtGammaF_twoSided_iff d₁ d₂).mpr (Or.inl h)

/-- **The sharp form: for a nondegenerate two-sided `D`, oddness is a condition on `d₁` alone.**
It does not constrain the colour leg. -/
theorem left_anticommute_of_isOddWrtGammaF (d₁ d₂ : HFBlock) (hd₂ : d₂ ≠ 0)
    (h : IsOddWrtGammaF (LinearMap.mulLeftRight ℝ (d₁, d₂))) :
    chiralityMatrix * d₁ + d₁ * chiralityMatrix = 0 :=
  ((isOddWrtGammaF_twoSided_iff d₁ d₂).mp h).resolve_right hd₂

/-- Consistency check against §4: `L Y = mulLeftRight (Y, 1)`, so `isOddWrtGammaF_yukawa` is the
general theorem at `d₂ = 1`. -/
theorem isOddWrtGammaF_yukawa' :
    IsOddWrtGammaF (LinearMap.mulLeftRight ℝ (yukawaBlock, 1)) :=
  isOddWrtGammaF_twoSided_of_left _ _ chirality_anticommute_yukawa

end Compatibility.NCG
