import CCM.NCG.OrderOne
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# NCG/WeakColour — the weak/colour assignment

Session **N-S3**. Governing map: `Formalization/Concept_Maps/Connes_SM_Map.md` rev 2 §5.
Predecessor: `NCG/OrderOne.lean` (N-S1), which proved order-one non-vacuous and left the explicit
embeddings open.

`bimod_order_zero` holds for **every** pair `π, π' : AFinite →ₐ[ℝ] HFBlock` — the proof is
`mul_assoc` and never looks at the embeddings. So the weak/colour assignment carries no order-zero
content, and this file is where the physics content of the finite geometry actually enters.

## The correspondence being claimed — CORE_MANDATES #8 4-tuple

This file asserts that a physical labelling corresponds to a Lean index. That is a bridge claim,
and it is exactly the shape that failed six times on 2026-07-30/31. The tuple, stated before the
first definition:

* **(i) Source.** `AFinite = ℂ × ℍ_ℝ × M₃(ℂ)`. Category: **unital associative ℝ-algebra**,
  `finrank ℝ = 24`. Not a ℂ-algebra — `ℍ_ℝ` is not one — and not a Lie algebra; the brackets in
  this strand are `ringCommutator` on an associative ring, never a `LieRing` structure on the
  source.
* **(ii) Target.** `HFBlock = M₄(ℂ)`. Category: **unital associative ℝ-algebra**, `finrank ℝ = 32`,
  carrying the `AFinite`-bimodule structure of `NCG/SpinorBimodule.lean` — left action on the
  **row** index, right action on the **column** index. The two `Fin 4`s are *different* physical
  labels: rows are `(↑_L, ↓_L, ↑_R, ↓_R)`, columns are `(ℓ, r, g, b)`.
* **(iii) Morphism type.** A **pair** of unital **ℝ**-algebra homomorphisms `(piWeak, piColour)`,
  each *non-injective with a named kernel* — `piWeak` annihilates the `M₃(ℂ)` summand, `piColour`
  annihilates the `ℍ` summand — and **jointly** faithful. Not ℂ-algebra homs: `piWeak` conjugates
  the `ℂ` summand into the `↓_R` slot, so it is ℝ-linear and not ℂ-linear, and no ℂ-linear map can
  do this. Not an isometry, not a bimodule isomorphism, not a bare linear injection.
* **(iv) Vacuity witness.** Two, because the cheap one is not enough.
  1. *Existence of an embedding is not the claim.* `piWitness` (N-S1 §4) is a unital ℝ-algebra hom
     `AFinite →ₐ[ℝ] HFBlock` and it **fails** joint faithfulness — `piWitness_not_jointlyFaithful`
     exhibits a nonzero element of `AFinite` it kills. So `jointly_faithful` is a property some
     embeddings lack, not a tautology about algebra homs.
  2. *The assignment is not a convention.* `orderOne_leptonProj` and `not_isOrderOne_swapped`
     exhibit **one** two-sided `D` that satisfies order-one for `(piWeak, piColour)` and **fails**
     it for `(piColour, piWeak)`. Which summand acts on which index is therefore content: swapping
     the legs changes which Dirac operators are admissible.

Without (iv) this file would be `order_zero_general` again — a statement true of everything, which
is what `A gate with no witness reproduces h_bimod in the other direction` means.

## What is deliberately NOT claimed

* **No uniqueness.** Nothing here says this is the *only* admissible assignment. The selection
  statement is N3 and is stated conditionally — see `OrderOne.lean` §5 and the Pati–Salam fence
  (`Connes_SM_Map.md` §0): relaxing order-one is definable and yields `SU(2)_R × SU(2)_L × SU(4)`.
* **No `D_F`.** `leptonProj` is a projector, not a Dirac operator: no self-adjointness, no oddness
  w.r.t. `γ_F`, no `J`-sign relation. That is N-S4.
* **No generation structure.** `HFBlock` is one generation. Generations enter through `D_F`.

## What is `[LB]` here and what is `[∥]` `[G]`

The split matters, because the physical *names* are the part a compiler cannot check.

* `[LB]` — **proved**: that the two legs have the kernels §3 states; that the pair separates points;
  that `piWitness` does not; that `leptonProj` is in one commutant and not the other; and that the
  same `D` is order-one for `(piWeak, piColour)` and not for `(piColour, piWeak)`. These are
  statements about `AFinite`, `M₄(ℂ)` and `IsOrderOne`, and they stand or fall in Lean.
* `[∥]` — **the dictionary**: that row index `0,1,2,3` *means* `(↑_L, ↓_L, ↑_R, ↓_R)` and column
  index *means* `(ℓ, r, g, b)`. No theorem can carry this; it is the identification of a formal
  index with a physical label, and it is inherited from `SpinorBimodule.lean` §1, whose convention
  this file follows exactly (`bimodL` = `mulLeft` = rows through `π`; `bimodR` = `mulRight` =
  columns through `π'`).

Reversing that dictionary would not make any theorem below false — it would rename them. What it
*cannot* do is make the two legs interchangeable, and that is why the gate is stated as an
asymmetry between the legs rather than as a property of either one.

## Notation `[G]`

`ringCommutator` throughout, never `⁅·,·⁆` — at `Module.End` the notation silently resolves to the
action bracket. See `NCG/Commutator.lean` ⚠ CORRECTION 2026-07-31.
-/

namespace Compatibility.NCG

open Matrix Quaternion

noncomputable section

/-! ## §1  The quaternion representation `ℍ → M₂(ℂ)`

Built with `QuaternionAlgebra.lift`, which is the universal property: supplying `i`, `j`, `k` with
the four defining relations yields the `ℝ`-algebra hom, so `map_mul` is Mathlib's obligation and not
ours. (Grepped the pin first, CORE_MANDATES #7: there is **no** `Quaternion.toMatrix` at v4.29 —
`grep -rn "Quaternion" Mathlib/` returns eight files, none of them a matrix representation. The
universal property is the substitute, and it is better than the missing lemma would have been.)

`Quaternion ℝ` unfolds to `QuaternionAlgebra ℝ (-1) 0 (-1)`, so `c₁ = -1`, `c₂ = 0`, `c₃ = -1`. -/

/-- The image of the quaternion unit `i`: `diag(I, -I)`. -/
def qI : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The image of the quaternion unit `j`. -/
def qJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The image of the quaternion unit `k = i * j`. -/
def qK : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

/-- The three matrices satisfy the quaternion relations at `c₁ = -1`, `c₂ = 0`, `c₃ = -1`. -/
def quatBasis : QuaternionAlgebra.Basis (R := ℝ) (Matrix (Fin 2) (Fin 2) ℂ) (-1) 0 (-1) where
  i := qI
  j := qJ
  k := qK
  i_mul_i := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [qI, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_j := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [qJ, Matrix.mul_apply, Fin.sum_univ_two]
  i_mul_j := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [qI, qJ, qK, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [qI, qJ, qK, Matrix.mul_apply, Fin.sum_univ_two]

/-- The quaternions as `2 × 2` complex matrices: `q ↦ q.re + q.imI • qI + q.imJ • qJ + q.imK • qK`.
An **ℝ**-algebra hom — it is not ℂ-linear, and cannot be: `ℍ` is not a ℂ-algebra. -/
def quatM2 : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  QuaternionAlgebra.lift quatBasis

theorem quatM2_apply (q : Quaternion ℝ) :
    quatM2 q = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) q.re
      + q.imI • qI + q.imJ • qJ + q.imK • qK := rfl

/-- The quaternion `j` itself, as the witness element of `ℍ`. -/
def jQuat : Quaternion ℝ := ⟨0, 0, 1, 0⟩

theorem quatM2_jQuat : quatM2 jQuat = qJ := by
  rw [quatM2_apply]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [jQuat, qI, qJ, qK, Matrix.algebraMap_eq_diagonal]

/-! ## §2  The two embeddings

The row index is the weak/chirality label `(↑_L, ↓_L, ↑_R, ↓_R)`; the column index is the
lepton-plus-colour label `(ℓ, r, g, b)`.

* **weak leg** (left action, rows): `ℍ` on the left-handed `2 × 2` block, `ℂ` on the right-handed
  block as `diag(λ, λ̄)`. The `M₃(ℂ)` summand does not appear.
* **colour leg** (right action, columns): `ℂ` on the lepton slot, `M₃(ℂ)` on the three colours —
  "the lepton is the fourth colour". The `ℍ` summand does not appear.

`diag(λ, λ̄)` is the standard embedding `ℂ ↪ ℍ` read through §1: `a + b i ↦ a + b·i_quat` has matrix
`diag(a + bI, a - bI)`. This is the step that is ℝ-linear and not ℂ-linear, and it is the reason
the hypercharge assignment is not a free choice. -/

/-- The weak-index matrix: quaternion block on the left-handed rows, `diag(λ, λ̄)` on the
right-handed rows. -/
def weakMat (lam : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) : HFBlock :=
  !![q 0 0, q 0 1, 0, 0;
     q 1 0, q 1 1, 0, 0;
     0,     0,     lam, 0;
     0,     0,     0,   star lam]

/-- The colour-index matrix: `λ` on the lepton slot, `m` on the three colour slots. -/
def colourMat (lam : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) : HFBlock :=
  !![lam, 0,     0,     0;
     0,   m 0 0, m 0 1, m 0 2;
     0,   m 1 0, m 1 1, m 1 2;
     0,   m 2 0, m 2 1, m 2 2]

theorem weakMat_one : weakMat 1 1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [weakMat]

theorem weakMat_mul (l₁ l₂ : ℂ) (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    weakMat (l₁ * l₂) (Q₁ * Q₂) = weakMat l₁ Q₁ * weakMat l₂ Q₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [weakMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, star_mul']

theorem weakMat_zero : weakMat 0 0 = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [weakMat]

theorem weakMat_add (l₁ l₂ : ℂ) (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    weakMat (l₁ + l₂) (Q₁ + Q₂) = weakMat l₁ Q₁ + weakMat l₂ Q₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [weakMat, star_add]

theorem colourMat_one : colourMat 1 1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [colourMat]

theorem colourMat_mul (l₁ l₂ : ℂ) (m₁ m₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    colourMat (l₁ * l₂) (m₁ * m₂) = colourMat l₁ m₁ * colourMat l₂ m₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [colourMat, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four]

theorem colourMat_zero : colourMat 0 0 = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [colourMat]

theorem colourMat_add (l₁ l₂ : ℂ) (m₁ m₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    colourMat (l₁ + l₂) (m₁ + m₂) = colourMat l₁ m₁ + colourMat l₂ m₂ := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [colourMat]

/-- **The weak embedding.** `(λ, q, m) ↦ q ⊕ diag(λ, λ̄)` on the row index. The colour summand `m`
does not appear — that is `piWeak_colour_blind`, and it is half the assignment. -/
def piWeak : AFinite →ₐ[ℝ] HFBlock where
  toFun a := weakMat a.1 (quatM2 a.2.1)
  map_one' := by
    show weakMat (1 : ℂ) (quatM2 1) = 1
    rw [map_one, weakMat_one]
  map_mul' x y := by
    show weakMat (x.1 * y.1) (quatM2 (x.2.1 * y.2.1)) = _
    rw [map_mul, weakMat_mul]
  map_zero' := by
    show weakMat (0 : ℂ) (quatM2 0) = 0
    rw [map_zero, weakMat_zero]
  map_add' x y := by
    show weakMat (x.1 + y.1) (quatM2 (x.2.1 + y.2.1)) = _
    rw [map_add, weakMat_add]
  commutes' r := by
    show weakMat ((algebraMap ℝ AFinite r).1) (quatM2 (algebraMap ℝ AFinite r).2.1) = _
    have h1 : ((algebraMap ℝ AFinite r).1 : ℂ) = algebraMap ℝ ℂ r := rfl
    have h2 : quatM2 (algebraMap ℝ AFinite r).2.1
        = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) r := by
      show quatM2 (algebraMap ℝ (Quaternion ℝ) r) = _
      rw [AlgHom.commutes]
    rw [h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weakMat, Matrix.algebraMap_eq_diagonal,
        Complex.coe_algebraMap, Complex.conj_ofReal]

/-- **The colour embedding.** `(λ, q, m) ↦ λ ⊕ m` on the column index — the lepton is the fourth
colour. The quaternion summand `q` does not appear: `piColour_weak_blind`. -/
def piColour : AFinite →ₐ[ℝ] HFBlock where
  toFun a := colourMat a.1 a.2.2
  map_one' := colourMat_one
  map_mul' x y := colourMat_mul x.1 y.1 x.2.2 y.2.2
  map_zero' := colourMat_zero
  map_add' x y := colourMat_add x.1 y.1 x.2.2 y.2.2
  commutes' r := by
    show colourMat ((algebraMap ℝ AFinite r).1) (algebraMap ℝ AFinite r).2.2 = _
    have h1 : ((algebraMap ℝ AFinite r).1 : ℂ) = algebraMap ℝ ℂ r := rfl
    have h2 : ((algebraMap ℝ AFinite r).2.2 : Matrix (Fin 3) (Fin 3) ℂ)
        = algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℂ) r := rfl
    rw [h1, h2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [colourMat, Matrix.algebraMap_eq_diagonal, Complex.coe_algebraMap]

@[simp] theorem piWeak_apply (a : AFinite) : piWeak a = weakMat a.1 (quatM2 a.2.1) := rfl

@[simp] theorem piColour_apply (a : AFinite) : piColour a = colourMat a.1 a.2.2 := rfl

/-! ## §3  What each leg is blind to

These two theorems **are** the assignment. Everything else in the file is either their input or
their consequence. Note that neither leg is injective on its own — that is not a defect, it is the
statement that the weak index does not see colour and the colour index does not see weak isospin. -/

/-- **The weak leg is colour-blind.** The `M₃(ℂ)` summand acts trivially on the row index. -/
theorem piWeak_colour_blind (m : Matrix (Fin 3) (Fin 3) ℂ) : piWeak (0, 0, m) = 0 := by
  show weakMat 0 (quatM2 0) = 0
  rw [map_zero, weakMat_zero]

/-- **The colour leg is weak-blind.** The `ℍ` summand acts trivially on the column index. -/
theorem piColour_weak_blind (q : Quaternion ℝ) : piColour (0, q, 0) = 0 := colourMat_zero

/-! ## §4  Joint faithfulness

Separately each leg has a kernel; **together** they separate points. This is the representation
axiom of the spectral triple, and §5 shows it is a property some embeddings lack. -/

theorem weakMat_eq_zero_iff (lam : ℂ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    weakMat lam Q = 0 ↔ lam = 0 ∧ Q = 0 := by
  constructor
  · intro h
    have h' : ∀ i j : Fin 4, weakMat lam Q i j = 0 := fun i j => by rw [h]; rfl
    refine ⟨h' 2 2, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h' 0 0
    · exact h' 0 1
    · exact h' 1 0
    · exact h' 1 1
  · rintro ⟨rfl, rfl⟩
    exact weakMat_zero

theorem colourMat_eq_zero_iff (lam : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) :
    colourMat lam m = 0 ↔ lam = 0 ∧ m = 0 := by
  constructor
  · intro h
    have h' : ∀ i j : Fin 4, colourMat lam m i j = 0 := fun i j => by rw [h]; rfl
    refine ⟨h' 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h' 1 1
    · exact h' 1 2
    · exact h' 1 3
    · exact h' 2 1
    · exact h' 2 2
    · exact h' 2 3
    · exact h' 3 1
    · exact h' 3 2
    · exact h' 3 3
  · rintro ⟨rfl, rfl⟩
    exact colourMat_zero

/-- `quatM2` is injective — `ℍ` is a division ring, so it has no proper two-sided ideals. -/
theorem quatM2_injective : Function.Injective quatM2 :=
  quatM2.toRingHom.injective

/-- A pair of embeddings **separates points** of `AFinite`: no summand of the algebra acts
trivially on `HFBlock` through both legs at once. -/
def JointlyFaithful (π π' : AFinite →ₐ[ℝ] HFBlock) : Prop :=
  ∀ a : AFinite, π a = 0 → π' a = 0 → a = 0

/-- **The weak/colour pair is jointly faithful.** Each leg has a kernel (§3); the two kernels
intersect in `0`. -/
theorem jointlyFaithful_weakColour : JointlyFaithful piWeak piColour := by
  intro a hw hc
  obtain ⟨hlam, hQ⟩ := (weakMat_eq_zero_iff _ _).1 hw
  obtain ⟨-, hm⟩ := (colourMat_eq_zero_iff _ _).1 hc
  have hq : a.2.1 = 0 := quatM2_injective (by rw [hQ, map_zero])
  exact Prod.ext_iff.mpr ⟨hlam, Prod.ext_iff.mpr ⟨hq, hm⟩⟩

/-! ## §5  The vacuity witnesses — CORE_MANDATES #8 field (iv)

Two, because the first alone would leave the *assignment* unwitnessed.

The failure mode being blocked: `order_zero_general` and `bimod_order_zero` hold for **every**
algebra and **every** pair of embeddings, which is exactly why order-zero carries no Standard-Model
content. A property of `(piWeak, piColour)` that every pair of embeddings also has would be the
same empty statement one rung up. -/

/-- **Witness 1 — existence of an embedding is not the claim.** `piWitness` (N-S1 §4) is a perfectly
good unital ℝ-algebra hom `AFinite →ₐ[ℝ] HFBlock`; it reads only the `ℂ` summand, so it kills `ℍ`
and `M₃(ℂ)` *both*. So `JointlyFaithful` is a real constraint, not a tautology about algebra homs —
which is precisely what field (iv) of the #8 tuple demands be exhibited rather than asserted. -/
theorem not_jointlyFaithful_piWitness : ¬ JointlyFaithful piWitness piWitness := by
  intro h
  have hz : piWitness ((0, 1, 0) : AFinite) = 0 := by
    rw [piWitness_apply]
    ext i j
    simp [Matrix.diagonal_apply]
  have : ((0, 1, 0) : AFinite) = 0 := h _ hz hz
  have h1 : (1 : Quaternion ℝ) = 0 := congrArg (fun a : AFinite => a.2.1) this
  exact one_ne_zero h1

/-- The lepton slot's projector — the `(ℓ, ℓ)` matrix unit on the **column** index. Physically:
"the lepton is the fourth colour". It is a projector, **not** a Dirac operator (N-S4). -/
def leptonProj : HFBlock := !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The `(↑_L, ↓_L)` matrix unit, used as the left leg of the test operator. -/
def weakOffDiag : HFBlock := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- A colour element: the `(r, r)` matrix unit inside the `M₃(ℂ)` summand. -/
def colourWitness : AFinite := (0, 0, !![1, 0, 0; 0, 0, 0; 0, 0, 0])

/-- `leptonProj` lies in the commutant of the **colour** embedding — it is block-diagonal for the
`1 + 3` splitting that `piColour` respects. -/
theorem leptonProj_mem_colour_commutant (b : AFinite) :
    ringCommutator (piColour b) leptonProj = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringCommutator, colourMat, leptonProj]

/-- …and **not** in the commutant of the **weak** embedding: the quaternion `j` mixes the two
left-handed rows, which `leptonProj` separates. This is the asymmetry between the legs, and it is
the whole content of the assignment. -/
theorem leptonProj_not_mem_weak_commutant :
    ringCommutator (piWeak (0, jQuat, 0)) leptonProj ≠ 0 := by
  intro h
  have h10 := congrArg (fun M => M 1 0) h
  simp [ringCommutator, quatM2_jQuat, weakMat, qJ, leptonProj] at h10

/-- `weakOffDiag` is not in the commutant of the colour embedding either. -/
theorem weakOffDiag_not_mem_colour_commutant :
    ringCommutator weakOffDiag (piColour colourWitness) ≠ 0 := by
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  simp [ringCommutator, colourWitness, weakOffDiag, colourMat] at h01

/-! ## §6  The order-one payoff

`not_isOrderOne_of_noncentral` (N-S1) says order-one fails as soon as **both** legs miss their
commutant. Since the two failures are independent, that upgrades to an iff, and the iff is what
turns §5's commutant facts into a statement about admissible Dirac operators. -/

/-- **Order-one for a two-sided `D`, in closed form.** `IsOrderOne` holds exactly when one leg lies
in the commutant of its own embedding. The `∀a∀b (P a ∨ Q b) ↔ (∀a P a) ∨ (∀b Q b)` step is where
the independence of the two legs is used. -/
theorem isOrderOne_twoSided_iff (π π' : AFinite →ₐ[ℝ] HFBlock) (d₁ d₂ : HFBlock) :
    IsOrderOne π π' (LinearMap.mulLeftRight ℝ (d₁, d₂)) ↔
      (∀ a : AFinite, ringCommutator d₁ (π a) = 0) ∨
      (∀ b : AFinite, ringCommutator (π' b) d₂ = 0) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
    exact not_isOrderOne_of_noncentral π π' d₁ d₂ a b ha hb h
  · rintro (h | h) <;> intro a b <;> rw [orderOne_bracket_twoSided]
    · rw [h a]; exact mulLeftRight_left_zero _
    · rw [h b]; exact mulLeftRight_right_zero _

/-- **Order-zero holds for the physical pair**, unconditionally and for the same reason it holds for
everything else. Stated here so the contrast with §6's asymmetry sits in one place. -/
theorem orderZero_holds_for_weakColour (a b : AFinite) :
    bimodL piWeak a ∘ₗ bimodR piColour b = bimodR piColour b ∘ₗ bimodL piWeak a :=
  bimod_order_zero piWeak piColour a b

/-- **A genuinely two-sided admissible `D`.** For the physical assignment, `x ↦ d₁ · x · leptonProj`
satisfies order-one for *any* left leg `d₁`, because the right leg sits in the colour commutant. -/
theorem isOrderOne_leptonProj (d₁ : HFBlock) :
    IsOrderOne piWeak piColour (LinearMap.mulLeftRight ℝ (d₁, leptonProj)) :=
  (isOrderOne_twoSided_iff _ _ _ _).2 (Or.inr leptonProj_mem_colour_commutant)

/-- **…and the same `D` fails order-one with the legs swapped.** -/
theorem not_isOrderOne_swapped :
    ¬ IsOrderOne piColour piWeak (LinearMap.mulLeftRight ℝ (weakOffDiag, leptonProj)) := by
  rw [isOrderOne_twoSided_iff]
  push Not
  exact ⟨⟨colourWitness, weakOffDiag_not_mem_colour_commutant⟩,
    ⟨(0, jQuat, 0), leptonProj_not_mem_weak_commutant⟩⟩

/-- **N-S3's gate: the weak/colour assignment is not a convention.**

One operator, two readings of the same pair of embeddings. Order-one holds when `ℍ` acts on the row
index and `M₃(ℂ)` on the column index, and **fails** when the legs are exchanged. So which summand
acts on which index changes *which Dirac operators are admissible* — the assignment is content, and
this is what `bimod_order_zero` provably could not see. -/
theorem assignment_not_interchangeable :
    IsOrderOne piWeak piColour (LinearMap.mulLeftRight ℝ (weakOffDiag, leptonProj)) ∧
      ¬ IsOrderOne piColour piWeak (LinearMap.mulLeftRight ℝ (weakOffDiag, leptonProj)) :=
  ⟨isOrderOne_leptonProj _, not_isOrderOne_swapped⟩

/-! ## §7  Status ledger

| Claim                                 | Status | Note                                        |
|---------------------------------------|--------|---------------------------------------------|
| `quatM2`                              | DEFINED| ℍ → M₂(ℂ) via `QuaternionAlgebra.lift`      |
| `piWeak` / `piColour`                 | DEFINED| **N-S3, the weak/colour assignment**        |
| `piWeak_colour_blind`                 | PROVED | the assignment, half 1                      |
| `piColour_weak_blind`                 | PROVED | the assignment, half 2                      |
| `jointlyFaithful_weakColour`          | PROVED | the pair separates points                   |
| `not_jointlyFaithful_piWitness`       | PROVED | **vacuity witness 1** — #8 field (iv)       |
| `isOrderOne_twoSided_iff`             | PROVED | commutant characterisation, both directions |
| `assignment_not_interchangeable`      | PROVED | **vacuity witness 2 — the N-S3 gate**       |
| `D_F` + self-adjointness, `γ_F`, `J`  | OPEN   | N-S4                                        |
| N3 classification                     | OPEN   | still `[∥]`; `OrderOne.lean` §5             |
-/

end

end Compatibility.NCG
