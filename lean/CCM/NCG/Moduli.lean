import CCM.NCG.DiracFamily
import CCM.NCG.RealCoords
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The moduli of the Chamseddine–Connes–Marcolli Dirac family `D(Y)`, one generation

**Prediction (recorded 12-18, before this file):** the phases are removable, so one generation has five real
moduli, the `|Y|`'s.

**The equivalence.** Two operators are equivalent if a unitary `U` of the carrier intertwines them and `U` commutes
with everything the triple is built from: `ℂ`-linear, isometric for `frobPairGen`, commuting with the left action
`π(a)` and the right action `π°(b)` for every `a, b ∈ A_F`, with the grading `Γm` and with the real structure `J`.

**The answer (this file).**
* `nodePhase u`: one phase per particle node (lepton-L, quark-L, `ν_R`, `e_R`, `u_R`, `d_R`), antiparticles by
  conjugation. It is a symmetry in the above sense (§2), and conjugating `D(Y)` by it multiplies the five couplings
  by `u₀ū₂, u₀ū₃, u₁ū₄, u₁ū₅, u₂²` (`nodePhase_diracY`, a polynomial identity).
* `diracY_equiv_abs`: every `D(Y)` is equivalent to `D(|Y|)`.
* `norms_eq_of_intertwine`: the five `|Y_i|` are invariants, using only `π`, `π°`, `Γm`, `ℂ`-linearity and
  isometry (`J` is not needed for this half).
* ★ `diracY_equiv_iff`: `D(Y) ~ D(Y')` iff `|Y_i| = |Y'_i|` for all five `i`. The moduli space is `ℝ≥0⁵`.

**Vacuity witness** (§5): the isospin swap commutes with `J`, `Γm`, is `ℂ`-linear and isometric, and maps
`D(ν, e, u, d, 0)` to `D(e, ν, d, u, 0)`. It does not commute with `π(ℂ_F)`. So the algebra condition is what keeps
`|Y_ν|` and `|Y_e|` apart.

**Proved since** (`SymmetryTorus.lean`, 12-19): every symmetry is a node phase (`isTripleSym_iff`, N1), so the
symmetry group is exactly a 6-torus (`tripleSymEquiv`, N2), and the stabiliser of a generic `D(Y)` is `U(1) × ℤ/2`
(`tripleStabEquiv`, N3). This settles what was first computed in floating point (scratch `moduli_check.py`: commutant
complex dim 12, real dim 12 with `J`, Lie algebra dim 6; Smith form `diag(1,1,1,1,2)`).
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The node-phase operator -/

/-- The particle node of the entry `(i, j)` of `M₄(ℂ)` (rows `↑L ↓L ↑R ↓R`, columns lepton, colour 1–3):
`0` lepton-L, `1` quark-L, `2` `ν_R`, `3` `e_R`, `4` `u_R`, `5` `d_R`. -/
def node (i j : Fin 4) : Fin 6 :=
  if i.val < 2 then (if j.val = 0 then 0 else 1)
  else if i.val = 2 then (if j.val = 0 then 2 else 4)
  else (if j.val = 0 then 3 else 5)

/-- The phase matrix: entry `(i, j)` is the phase of its node. -/
def phaseMat (u : Fin 6 → ℂ) : HFBlock := Matrix.of fun i j => u (node i j)

/-- Entrywise multiplication by a fixed matrix, as an `ℝ`-linear map. -/
noncomputable def hadL (M : HFBlock) : HFBlock →ₗ[ℝ] HFBlock where
  toFun x := M ⊙ x
  map_add' x y := by ext i j; simp [hadamard_apply, mul_add]
  map_smul' r x := by ext i j; simp [hadamard_apply]; ring

@[simp] theorem hadL_apply (M x : HFBlock) : hadL M x = M ⊙ x := rfl

/-- **The node-phase operator**: `x ↦ Φ ⊙ x` on particles, `y ↦ Φᴴ ⊙ y` on antiparticles. -/
noncomputable def nodePhase (u : Fin 6 → ℂ) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (hadL (phaseMat u)) (hadL (phaseMat u)ᴴ)

@[simp] theorem nodePhase_apply (u : Fin 6 → ℂ) (p : HFGen) :
    nodePhase u p = (phaseMat u ⊙ p.1, (phaseMat u)ᴴ ⊙ p.2) := rfl

/-- What conjugation by `nodePhase u` does to the couplings. -/
noncomputable def rotY (u : Fin 6 → ℂ) (Y : Yukawa) : Yukawa :=
  ⟨u 0 * star (u 2) * Y.nu, u 0 * star (u 3) * Y.e, u 1 * star (u 4) * Y.u, u 1 * star (u 5) * Y.d,
    u 2 * u 2 * Y.R⟩

/-- ★ **Conjugation identity** (no unit assumption): `Φ(u) D(Y) Φ(ū) = D(rot u Y)`. -/
theorem nodePhase_diracY_star (u : Fin 6 → ℂ) (Y : Yukawa) (p : HFGen) :
    nodePhase u (diracY Y (nodePhase (star u) p)) = diracY (rotY u Y) p := by
  obtain ⟨x, y⟩ := p
  simp only [nodePhase_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [single_apply, hadamard_apply, phaseMat, node, conjTranspose_apply, rotY] <;> ring

/-! ## §2  Unit phases are symmetries of the triple -/

/-- `u` is a vector of unit phases. -/
def IsUnitPhase (u : Fin 6 → ℂ) : Prop := ∀ k, star (u k) * u k = 1

theorem IsUnitPhase.mul_star {u : Fin 6 → ℂ} (hu : IsUnitPhase u) (k : Fin 6) : u k * star (u k) = 1 := by
  rw [mul_comm]; exact hu k

theorem IsUnitPhase.conj {u : Fin 6 → ℂ} (hu : IsUnitPhase u) : IsUnitPhase (star u) := fun k => by
  simpa [Pi.star_apply] using hu.mul_star k

theorem IsUnitPhase.mul {u v : Fin 6 → ℂ} (hu : IsUnitPhase u) (hv : IsUnitPhase v) : IsUnitPhase (u * v) :=
  fun k => by
    simp only [Pi.mul_apply, star_mul']
    linear_combination (star (v k) * v k) * hu k + hv k

/-- Composition multiplies the phases. -/
theorem nodePhase_comp (u v : Fin 6 → ℂ) (p : HFGen) :
    nodePhase u (nodePhase v p) = nodePhase (u * v) p := by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp [hadamard_apply, phaseMat, conjTranspose_apply, star_mul'] <;> ring

theorem nodePhase_one (p : HFGen) : nodePhase 1 p = p := by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext i j <;> simp [hadamard_apply, phaseMat, conjTranspose_apply]

theorem star_mul_eq_one {u : Fin 6 → ℂ} (hu : IsUnitPhase u) : star u * u = 1 := by
  funext k; simpa using hu k

theorem mul_star_eq_one {u : Fin 6 → ℂ} (hu : IsUnitPhase u) : u * star u = 1 := by
  funext k; simpa using hu.mul_star k

/-- The inverse of `nodePhase u` is `nodePhase ū`. -/
theorem nodePhase_star_nodePhase {u : Fin 6 → ℂ} (hu : IsUnitPhase u) (p : HFGen) :
    nodePhase (star u) (nodePhase u p) = p := by
  rw [nodePhase_comp, star_mul_eq_one hu, nodePhase_one]

theorem nodePhase_nodePhase_star {u : Fin 6 → ℂ} (hu : IsUnitPhase u) (p : HFGen) :
    nodePhase u (nodePhase (star u) p) = p := by
  rw [nodePhase_comp, mul_star_eq_one hu, nodePhase_one]

theorem nodePhase_bijective {u : Fin 6 → ℂ} (hu : IsUnitPhase u) : Function.Bijective (nodePhase u) :=
  ⟨fun p q h => by rw [← nodePhase_star_nodePhase hu p, h, nodePhase_star_nodePhase hu],
   fun p => ⟨nodePhase (star u) p, nodePhase_nodePhase_star hu p⟩⟩

theorem unit_term (c a b : ℂ) (hc : star c * c = 1) : star (c * a) * (c * b) = star a * b := by
  rw [star_mul']; linear_combination (star a * b) * hc

theorem frobPair_hadamard (M x y : HFBlock) (h : ∀ i j, star (M i j) * M i j = 1) :
    frobPair (M ⊙ x) (M ⊙ y) = frobPair x y := by
  simp only [frobPair, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, hadamard_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => unit_term _ _ _ (h k i)

/-- Isometry for the Frobenius pairing on both copies. -/
theorem frobPairGen_nodePhase {u : Fin 6 → ℂ} (hu : IsUnitPhase u) (p q : HFGen) :
    frobPairGen (nodePhase u p) (nodePhase u q) = frobPairGen p q := by
  have h1 : ∀ i j, star (phaseMat u i j) * phaseMat u i j = 1 := fun i j => hu _
  have h2 : ∀ i j, star ((phaseMat u)ᴴ i j) * (phaseMat u)ᴴ i j = 1 := fun i j => by
    simpa [conjTranspose_apply] using hu.mul_star _
  simp only [frobPairGen, nodePhase_apply, frobPair_hadamard _ _ _ h1, frobPair_hadamard _ _ _ h2]

/-- `ℂ`-linearity. -/
theorem isCLinearGen_nodePhase (u : Fin 6 → ℂ) : IsCLinearGen (nodePhase u) := fun p => by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext i j <;> simp [hadamard_apply] <;> ring

theorem hadamard_weakMat_mul (u : Fin 6 → ℂ) (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (x : HFBlock) :
    phaseMat u ⊙ (weakMat l q * x) = weakMat l q * (phaseMat u ⊙ x) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, weakMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, phaseMat,
      node] <;> ring

theorem hadamard_mul_colourMat (u : Fin 6 → ℂ) (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (x : HFBlock) :
    phaseMat u ⊙ (x * colourMat l m) = (phaseMat u ⊙ x) * colourMat l m := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, colourMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, phaseMat,
      node] <;> ring

theorem hadamardH_colourMat_mul (u : Fin 6 → ℂ) (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (y : HFBlock) :
    (phaseMat u)ᴴ ⊙ (colourMat l m * y) = colourMat l m * ((phaseMat u)ᴴ ⊙ y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, colourMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, phaseMat,
      node, conjTranspose_apply] <;> ring

theorem hadamardH_mul_weakMat (u : Fin 6 → ℂ) (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (y : HFBlock) :
    (phaseMat u)ᴴ ⊙ (y * weakMat l q) = ((phaseMat u)ᴴ ⊙ y) * weakMat l q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamard_apply, weakMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, phaseMat,
      node, conjTranspose_apply] <;> ring

/-- Commutes with the left action `π(a)`. -/
theorem nodePhase_bimodLCCM (u : Fin 6 → ℂ) (a : AFinite) :
    nodePhase u * bimodLCCM a = bimodLCCM a * nodePhase u := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [bimodLCCM, L, hadamard_weakMat_mul, hadamardH_colourMat_mul]

/-- Commutes with the right action `π°(b)`. -/
theorem nodePhase_bimodRCCM (u : Fin 6 → ℂ) (b : AFinite) :
    nodePhase u * bimodRCCM b = bimodRCCM b * nodePhase u := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [bimodRCCM, R_op, hadamard_mul_colourMat, hadamardH_mul_weakMat]

/-- Commutes with the real structure `J`. -/
theorem nodePhase_swapJ (u : Fin 6 → ℂ) : nodePhase u * swapJ = swapJ * nodePhase u := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> ext i j <;>
    simp [hadamard_apply, conjTranspose_apply, star_mul']

/-- Commutes with the grading `Γm`. -/
theorem nodePhase_gammaMixGen (u : Fin 6 → ℂ) : nodePhase u * gammaMixGen = gammaMixGen * nodePhase u := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gammaMixGen, gammaF, L, R_op, chiralityMatrix, hadamard_apply, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, phaseMat, node, conjTranspose_apply]

/-- ★ With unit phases, `nodePhase u` intertwines `D(Y)` and `D(rot u Y)`. -/
theorem nodePhase_diracY {u : Fin 6 → ℂ} (hu : IsUnitPhase u) (Y : Yukawa) :
    nodePhase u * diracY Y = diracY (rotY u Y) * nodePhase u := by
  refine LinearMap.ext fun p => ?_
  simp only [Module.End.mul_apply]
  rw [← nodePhase_diracY_star u Y (nodePhase u p), nodePhase_star_nodePhase hu]

/-! ## §3  The phases are removable -/

/-- The symmetries of the triple: `ℂ`-linear, isometric, bijective, commuting with `π`, `π°`, `Γm`, `J`. -/
structure IsTripleSym (U : HFGen →ₗ[ℝ] HFGen) : Prop where
  cLinear : IsCLinearGen U
  isometry : ∀ p q, frobPairGen (U p) (U q) = frobPairGen p q
  bijective : Function.Bijective U
  commL : ∀ a, U * bimodLCCM a = bimodLCCM a * U
  commR : ∀ b, U * bimodRCCM b = bimodRCCM b * U
  commGamma : U * gammaMixGen = gammaMixGen * U
  commJ : U * swapJ = swapJ * U

theorem isTripleSym_nodePhase {u : Fin 6 → ℂ} (hu : IsUnitPhase u) : IsTripleSym (nodePhase u) where
  cLinear := isCLinearGen_nodePhase u
  isometry := frobPairGen_nodePhase hu
  bijective := nodePhase_bijective hu
  commL := nodePhase_bimodLCCM u
  commR := nodePhase_bimodRCCM u
  commGamma := nodePhase_gammaMixGen u
  commJ := nodePhase_swapJ u

/-- `D` and `D'` are equivalent: some symmetry of the triple intertwines them. -/
def DiracEquiv (D D' : HFGen →ₗ[ℝ] HFGen) : Prop := ∃ U, IsTripleSym U ∧ U * D = D' * U

/-- The couplings' moduli, as couplings. -/
noncomputable def absY (Y : Yukawa) : Yukawa := ⟨‖Y.nu‖, ‖Y.e‖, ‖Y.u‖, ‖Y.d‖, ‖Y.R‖⟩

/-- `e^{iθ}`. -/
noncomputable def cis (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem star_cis (θ : ℝ) : star (cis θ) = cis (-θ) := by
  rw [cis, cis, Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

theorem cis_mul (a b : ℝ) : cis a * cis b = cis (a + b) := by
  rw [cis, cis, cis, ← Complex.exp_add]; push_cast; ring_nf

theorem cis_neg_arg_mul (z : ℂ) : cis (-Complex.arg z) * z = ‖z‖ := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [show Complex.exp (↑(Complex.arg z) * Complex.I) = cis (Complex.arg z) from rfl]
  rw [mul_left_comm, cis_mul]; simp [cis]

theorem isUnitPhase_cis (θ : Fin 6 → ℝ) : IsUnitPhase fun k => cis (θ k) := fun k => by
  simp only [star_cis, cis_mul, neg_add_cancel]; simp [cis]

/-- The angles that remove the five phases. -/
noncomputable def removalAngles (Y : Yukawa) : Fin 6 → ℝ :=
  let t2 := -Complex.arg Y.R / 2
  let t0 := t2 - Complex.arg Y.nu
  ![t0, 0, t2, t0 + Complex.arg Y.e, Complex.arg Y.u, Complex.arg Y.d]

theorem rotY_removal (Y : Yukawa) : rotY (fun k => cis (removalAngles Y k)) Y = absY Y := by
  have e0 : removalAngles Y 0 = -Complex.arg Y.R / 2 - Complex.arg Y.nu := rfl
  have e1 : removalAngles Y 1 = 0 := rfl
  have e2 : removalAngles Y 2 = -Complex.arg Y.R / 2 := rfl
  have e3 : removalAngles Y 3 = -Complex.arg Y.R / 2 - Complex.arg Y.nu + Complex.arg Y.e := rfl
  have e4 : removalAngles Y 4 = Complex.arg Y.u := rfl
  have e5 : removalAngles Y 5 = Complex.arg Y.d := rfl
  simp only [rotY, absY, e0, e1, e2, e3, e4, e5, star_cis, cis_mul]
  congr 1
  · rw [← cis_neg_arg_mul Y.nu]; congr 2; ring
  · rw [← cis_neg_arg_mul Y.e]; congr 2; ring
  · rw [← cis_neg_arg_mul Y.u]; congr 2; ring
  · rw [← cis_neg_arg_mul Y.d]; congr 2; ring
  · rw [← cis_neg_arg_mul Y.R]; congr 2; ring

/-- ★ **The phases are removable**: every `D(Y)` is equivalent to `D(|Y|)`, by a node-phase symmetry. -/
theorem diracY_equiv_abs (Y : Yukawa) : DiracEquiv (diracY Y) (diracY (absY Y)) :=
  ⟨_, isTripleSym_nodePhase (isUnitPhase_cis (removalAngles Y)), by
    rw [nodePhase_diracY (isUnitPhase_cis _), rotY_removal]⟩

/-! ## §4  The five moduli are invariants

For each node vector below, a product of elements of `π(A_F)`, `π°(A_F)`, `Γm` and complex scalars is the
projection onto its line. A `U` that commutes with those (and is `ℂ`-linear) maps the line to itself, and an
isometry does so by a unit factor. `J` is not used. -/

section Invariance

variable {U : HFGen →ₗ[ℝ] HFGen}

theorem cLinear_smul (hC : IsCLinearGen U) (z : ℂ) (p : HFGen) : U (z • p) = z • U p := by
  have key : ∀ q : HFGen, z • q = z.re • q + z.im • (Complex.I • q) := fun q => by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [Complex.ext_iff] <;> ring
  rw [key, key, map_add, map_smul, map_smul, hC]

/-- Algebra elements used for the projections. -/
noncomputable def aOne : AFinite := (1, 0, 0)
noncomputable def aI : AFinite := (Complex.I, 0, 0)
noncomputable def aH : AFinite := (0, 1, 0)
noncomputable def iQuat : Quaternion ℝ := ⟨0, 1, 0, 0⟩
noncomputable def aQ : AFinite := (0, iQuat, 0)
noncomputable def aM : AFinite := (0, 0, single 0 0 1)

/-- Row projections (`π`), column projections (`π°`), chirality projections (`Γm`). -/
noncomputable def prL2 (p : HFGen) : HFGen := (1 / 2 : ℂ) • (bimodLCCM aOne p - Complex.I • bimodLCCM aI p)
noncomputable def prL3 (p : HFGen) : HFGen := (1 / 2 : ℂ) • (bimodLCCM aOne p + Complex.I • bimodLCCM aI p)
noncomputable def prL0 (p : HFGen) : HFGen := (1 / 2 : ℂ) • (bimodLCCM aH p - Complex.I • bimodLCCM aQ p)
noncomputable def prL1 (p : HFGen) : HFGen := (1 / 2 : ℂ) • (bimodLCCM aH p + Complex.I • bimodLCCM aQ p)
noncomputable def prRlep (p : HFGen) : HFGen := bimodRCCM aOne p
noncomputable def prRcol (p : HFGen) : HFGen := bimodRCCM aM p
noncomputable def prR0 (p : HFGen) : HFGen := (1 / 2 : ℂ) • (bimodRCCM aOne p - Complex.I • bimodRCCM aI p)
noncomputable def prGp (p : HFGen) : HFGen := (1 / 2 : ℂ) • (p + gammaMixGen p)
noncomputable def prGm (p : HFGen) : HFGen := (1 / 2 : ℂ) • (p - gammaMixGen p)

section Commute
variable (hC : IsCLinearGen U) (hL : ∀ a, U * bimodLCCM a = bimodLCCM a * U)
  (hR : ∀ b, U * bimodRCCM b = bimodRCCM b * U) (hG : U * gammaMixGen = gammaMixGen * U)
include hC

theorem commL_apply (hL : ∀ a, U * bimodLCCM a = bimodLCCM a * U) (a : AFinite) (p : HFGen) :
    U (bimodLCCM a p) = bimodLCCM a (U p) := LinearMap.congr_fun (hL a) p

theorem commR_apply (hR : ∀ b, U * bimodRCCM b = bimodRCCM b * U) (b : AFinite) (p : HFGen) :
    U (bimodRCCM b p) = bimodRCCM b (U p) := LinearMap.congr_fun (hR b) p

theorem commG_apply (hG : U * gammaMixGen = gammaMixGen * U) (p : HFGen) :
    U (gammaMixGen p) = gammaMixGen (U p) := LinearMap.congr_fun hG p

include hL in
theorem comm_prL2 (p : HFGen) : U (prL2 p) = prL2 (U p) := by
  simp only [prL2, cLinear_smul hC, map_sub, commL_apply hC hL]
include hL in
theorem comm_prL3 (p : HFGen) : U (prL3 p) = prL3 (U p) := by
  simp only [prL3, cLinear_smul hC, map_add, commL_apply hC hL]
include hL in
theorem comm_prL0 (p : HFGen) : U (prL0 p) = prL0 (U p) := by
  simp only [prL0, cLinear_smul hC, map_sub, commL_apply hC hL]
include hL in
theorem comm_prL1 (p : HFGen) : U (prL1 p) = prL1 (U p) := by
  simp only [prL1, cLinear_smul hC, map_add, commL_apply hC hL]
include hR in
theorem comm_prRlep (p : HFGen) : U (prRlep p) = prRlep (U p) := commR_apply hC hR _ p
include hR in
theorem comm_prRcol (p : HFGen) : U (prRcol p) = prRcol (U p) := commR_apply hC hR _ p
include hR in
theorem comm_prR0 (p : HFGen) : U (prR0 p) = prR0 (U p) := by
  simp only [prR0, cLinear_smul hC, map_sub, commR_apply hC hR]
include hG in
theorem comm_prGp (p : HFGen) : U (prGp p) = prGp (U p) := by
  simp only [prGp, cLinear_smul hC, map_add, commG_apply hC hG]
include hG in
theorem comm_prGm (p : HFGen) : U (prGm p) = prGm (U p) := by
  simp only [prGm, cLinear_smul hC, map_sub, commG_apply hC hG]

end Commute

/-- The node vectors: particle `ν_R, e_R, u_R, d_R` (colour 1), `ν_L, e_L, u_L, d_L`, antiparticle `ν̄_R`. -/
noncomputable def vNuR : HFGen := (single 2 0 1, 0)
noncomputable def vER : HFGen := (single 3 0 1, 0)
noncomputable def vUR : HFGen := (single 2 1 1, 0)
noncomputable def vDR : HFGen := (single 3 1 1, 0)
noncomputable def wNuL : HFGen := (single 0 0 1, 0)
noncomputable def wEL : HFGen := (single 1 0 1, 0)
noncomputable def wUL : HFGen := (single 0 1 1, 0)
noncomputable def wDL : HFGen := (single 1 1 1, 0)
noncomputable def wNuRbar : HFGen := (0, single 0 2 1)

/-! Each projection is a left or right multiplication by a diagonal of `single`s. -/

theorem mW2 : (1 / 2 : ℂ) • (weakMat 1 (quatM2 0) - Complex.I • weakMat Complex.I (quatM2 0)) = single 2 2 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [weakMat, Complex.conj_I]) <;> norm_num
theorem mC2 : (1 / 2 : ℂ) • (colourMat 1 0 - Complex.I • colourMat Complex.I 0) = single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [colourMat]) <;> norm_num
theorem mW3 : (1 / 2 : ℂ) • (weakMat 1 (quatM2 0) + Complex.I • weakMat Complex.I (quatM2 0)) = single 3 3 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [weakMat, Complex.conj_I]) <;> norm_num
theorem mC3 : (1 / 2 : ℂ) • (colourMat 1 0 + Complex.I • colourMat Complex.I 0) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [colourMat]) <;> norm_num
theorem quatM2_iQuat : quatM2 iQuat = qI := by simp [quatM2_apply, iQuat]
theorem mW0 : (1 / 2 : ℂ) • (weakMat 0 (quatM2 1) - Complex.I • weakMat 0 (quatM2 iQuat)) = single 0 0 1 := by
  rw [quatM2_iQuat, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [weakMat, qI]) <;> norm_num
theorem mW1 : (1 / 2 : ℂ) • (weakMat 0 (quatM2 1) + Complex.I • weakMat 0 (quatM2 iQuat)) = single 1 1 1 := by
  rw [quatM2_iQuat, map_one]
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [weakMat, qI]) <;> norm_num
theorem mR0 : (1 / 2 : ℂ) • (colourMat 1 0 - Complex.I • colourMat Complex.I 0) = single 0 0 1 := mC2
theorem mRw2 : (1 / 2 : ℂ) • (weakMat 1 (quatM2 0) - Complex.I • weakMat Complex.I (quatM2 0)) = single 2 2 1 :=
  mW2
theorem mRlep : weakMat 1 (quatM2 0) = single 2 2 1 + single 3 3 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [weakMat]) <;> norm_num
theorem mClep : colourMat 1 0 = single 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [colourMat]) <;> norm_num
theorem mCcol : colourMat 0 (single 0 0 1) = single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [colourMat]) <;> norm_num
theorem mGp : (1 / 2 : ℂ) • (1 + chiralityMatrix) = single 0 0 1 + single 1 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [chiralityMatrix, Matrix.one_apply]) <;> norm_num
theorem mGm : (1 / 2 : ℂ) • (1 - chiralityMatrix) = single 2 2 1 + single 3 3 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> (try simp [chiralityMatrix, Matrix.one_apply]) <;> norm_num

theorem prL2_eq (p : HFGen) : prL2 p = (single 2 2 1 * p.1, single 0 0 1 * p.2) := by
  refine Prod.ext ?_ ?_
  · rw [← mW2]; simp [prL2, bimodLCCM, L, aOne, aI, Matrix.smul_mul, Matrix.sub_mul]
  · rw [← mC2]; simp [prL2, bimodLCCM, L, aOne, aI, Matrix.smul_mul, Matrix.sub_mul]
theorem prL3_eq (p : HFGen) : prL3 p = (single 3 3 1 * p.1, 0) := by
  refine Prod.ext ?_ ?_
  · rw [← mW3]; simp [prL3, bimodLCCM, L, aOne, aI, Matrix.smul_mul, Matrix.add_mul]
  · have := congrArg (· * p.2) mC3
    simp only [Matrix.zero_mul] at this
    rw [← this]; simp [prL3, bimodLCCM, L, aOne, aI, Matrix.smul_mul, Matrix.add_mul]
theorem prL0_eq (p : HFGen) : prL0 p = (single 0 0 1 * p.1, 0) := by
  refine Prod.ext ?_ ?_
  · rw [← mW0]; simp [prL0, bimodLCCM, L, aH, aQ, Matrix.smul_mul, Matrix.sub_mul]
  · simp [prL0, bimodLCCM, L, aH, aQ, colourMat_zero]
theorem prL1_eq (p : HFGen) : prL1 p = (single 1 1 1 * p.1, 0) := by
  refine Prod.ext ?_ ?_
  · rw [← mW1]; simp [prL1, bimodLCCM, L, aH, aQ, Matrix.smul_mul, Matrix.add_mul]
  · simp [prL1, bimodLCCM, L, aH, aQ, colourMat_zero]
theorem prRlep_eq (p : HFGen) : prRlep p = (p.1 * single 0 0 1, p.2 * (single 2 2 1 + single 3 3 1)) := by
  refine Prod.ext ?_ ?_
  · rw [← mClep]; simp [prRlep, bimodRCCM, R_op, aOne]
  · rw [← mRlep]; simp [prRlep, bimodRCCM, R_op, aOne]
theorem prRcol_eq (p : HFGen) : prRcol p = (p.1 * single 1 1 1, 0) := by
  refine Prod.ext ?_ ?_
  · rw [← mCcol]; simp [prRcol, bimodRCCM, R_op, aM]
  · simp [prRcol, bimodRCCM, R_op, aM, weakMat_zero]
theorem prR0_eq (p : HFGen) : prR0 p = (p.1 * single 0 0 1, p.2 * single 2 2 1) := by
  refine Prod.ext ?_ ?_
  · rw [← mR0]; simp [prR0, bimodRCCM, R_op, aOne, aI, Matrix.mul_smul, Matrix.mul_sub]
  · rw [← mRw2]; simp [prR0, bimodRCCM, R_op, aOne, aI, Matrix.mul_smul, Matrix.mul_sub]
theorem prGp_eq (p : HFGen) : prGp p = ((single 0 0 1 + single 1 1 1) * p.1, p.2 * (single 2 2 1 + single 3 3 1)) := by
  refine Prod.ext ?_ ?_
  · rw [← mGp]; simp [prGp, gammaMixGen, gammaF, L, Matrix.smul_mul, Matrix.add_mul]
  · have h : p.2 * (single 2 2 1 + single 3 3 1) = (1 / 2 : ℂ) • (p.2 + p.2 * -chiralityMatrix) := by
      rw [← mGm, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg]
    rw [h]; simp [prGp, gammaMixGen, R_op]
theorem prGm_eq (p : HFGen) : prGm p = ((single 2 2 1 + single 3 3 1) * p.1, p.2 * (single 0 0 1 + single 1 1 1)) := by
  refine Prod.ext ?_ ?_
  · rw [← mGm]; simp [prGm, gammaMixGen, gammaF, L, Matrix.smul_mul, Matrix.sub_mul]
  · have h : p.2 * (single 0 0 1 + single 1 1 1) = (1 / 2 : ℂ) • (p.2 - p.2 * -chiralityMatrix) := by
      rw [← mGp, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add]
    rw [h]; simp [prGm, gammaMixGen, R_op]


theorem proj_nuR (p : HFGen) : prGm (prRlep (prL2 p)) = p.1 2 0 • vNuR := by
  rw [prL2_eq, prRlep_eq, prGm_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_eR (p : HFGen) : prRlep (prL3 p) = p.1 3 0 • vER := by
  rw [prL3_eq, prRlep_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_uR (p : HFGen) : prRcol (prL2 p) = p.1 2 1 • vUR := by
  rw [prL2_eq, prRcol_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_dR (p : HFGen) : prRcol (prL3 p) = p.1 3 1 • vDR := by
  rw [prL3_eq, prRcol_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_nuL (p : HFGen) : prRlep (prL0 p) = p.1 0 0 • wNuL := by
  rw [prL0_eq, prRlep_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_eL (p : HFGen) : prRlep (prL1 p) = p.1 1 0 • wEL := by
  rw [prL1_eq, prRlep_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_uL (p : HFGen) : prRcol (prL0 p) = p.1 0 1 • wUL := by
  rw [prL0_eq, prRcol_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_dL (p : HFGen) : prRcol (prL1 p) = p.1 1 1 • wDL := by
  rw [prL1_eq, prRcol_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
theorem proj_nuRbar (p : HFGen) : prGp (prR0 (prL2 p)) = p.2 0 2 • wNuRbar := by
  rw [prL2_eq, prR0_eq, prGp_eq]; refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vNuR, vER, vUR, vDR, wNuL, wEL, wUL, wDL, wNuRbar, Matrix.mul_apply, Fin.sum_univ_four, single_apply]

/-! ### Lines, unit factors, and the edges of `D(Y)` -/

theorem line_of {Q : HFGen → HFGen} (hQ : ∀ p, U (Q p) = Q (U p)) {v : HFGen} {c : HFGen → ℂ}
    (hform : ∀ p, Q p = c p • v) (hv : c v = 1) : U v = c (U v) • v := by
  have hv' : Q v = v := by rw [hform, hv, one_smul]
  calc U v = U (Q v) := by rw [hv']
    _ = Q (U v) := hQ v
    _ = c (U v) • v := hform _

theorem frobPairGen_smul (c : ℂ) (p : HFGen) :
    frobPairGen (c • p) (c • p) = star c * c * frobPairGen p p := by
  simp only [frobPairGen, Prod.smul_fst, Prod.smul_snd, frobPair_smul_left, frobPair_smul_right,
    Complex.star_def]; ring

theorem norm_one_of_line (hiso : ∀ p, frobPairGen (U p) (U p) = frobPairGen p p) {v : HFGen} {c : ℂ}
    (hv : U v = c • v) (h1 : frobPairGen v v = 1) : ‖c‖ = 1 := by
  have h := hiso v
  rw [hv, frobPairGen_smul, h1, mul_one, Complex.star_def, Complex.conj_mul'] at h
  have h2 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg c]

theorem norm_eq_of_edge {a a' cv cw : ℂ} (h : a * cw = cv * a') (hv : ‖cv‖ = 1) (hw : ‖cw‖ = 1) :
    ‖a‖ = ‖a'‖ := by
  have := congrArg norm h
  simpa [norm_mul, hv, hw] using this

theorem frobPairGen_single1 (i j : Fin 4) : frobPairGen ((single i j 1 : HFBlock), 0) (single i j 1, 0) = 1 := by
  simp [frobPairGen, frobPair, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, single_apply]
theorem frobPairGen_single2 (i j : Fin 4) : frobPairGen (0, (single i j 1 : HFBlock)) (0, single i j 1) = 1 := by
  simp [frobPairGen, frobPair, Matrix.trace, Matrix.mul_apply, conjTranspose_apply, single_apply]

theorem diracY_vNuR (Y : Yukawa) : diracY Y vNuR = Y.nu • wNuL + star Y.R • wNuRbar := by
  simp only [vNuR, wNuL, wNuRbar, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [single_apply]
theorem diracY_vER (Y : Yukawa) : diracY Y vER = Y.e • wEL := by
  simp only [vER, wEL, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [single_apply]
theorem diracY_vUR (Y : Yukawa) : diracY Y vUR = Y.u • wUL := by
  simp only [vUR, wUL, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [single_apply]
theorem diracY_vDR (Y : Yukawa) : diracY Y vDR = Y.d • wDL := by
  simp only [vDR, wDL, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [single_apply]

/-- ★ **The five `|Y_i|` are invariants.** Any `ℂ`-linear isometry commuting with `π(A_F)`, `π°(A_F)` and `Γm`
that intertwines `D(Y)` with `D(Y')` preserves all five moduli. -/
theorem norms_eq_of_intertwine (hC : IsCLinearGen U) (hiso : ∀ p, frobPairGen (U p) (U p) = frobPairGen p p)
    (hL : ∀ a, U * bimodLCCM a = bimodLCCM a * U) (hR : ∀ b, U * bimodRCCM b = bimodRCCM b * U)
    (hG : U * gammaMixGen = gammaMixGen * U) {Y Y' : Yukawa} (h : U * diracY Y = diracY Y' * U) :
    ‖Y.nu‖ = ‖Y'.nu‖ ∧ ‖Y.e‖ = ‖Y'.e‖ ∧ ‖Y.u‖ = ‖Y'.u‖ ∧ ‖Y.d‖ = ‖Y'.d‖ ∧ ‖Y.R‖ = ‖Y'.R‖ := by
  have hD' := isCLinearGen_diracY Y'
  -- the nine lines, each with an opaque factor
  obtain ⟨cNuR, lNuR⟩ : ∃ c, U vNuR = c • vNuR := ⟨_, line_of (fun p => by
    rw [comm_prGm hC hG, comm_prRlep hC hR, comm_prL2 hC hL]) proj_nuR (by simp [vNuR])⟩
  obtain ⟨cER, lER⟩ : ∃ c, U vER = c • vER := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR, comm_prL3 hC hL]) proj_eR (by simp [vER])⟩
  obtain ⟨cUR, lUR⟩ : ∃ c, U vUR = c • vUR := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR, comm_prL2 hC hL]) proj_uR (by simp [vUR])⟩
  obtain ⟨cDR, lDR⟩ : ∃ c, U vDR = c • vDR := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR, comm_prL3 hC hL]) proj_dR (by simp [vDR])⟩
  obtain ⟨cNuL, lNuL⟩ : ∃ c, U wNuL = c • wNuL := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR, comm_prL0 hC hL]) proj_nuL (by simp [wNuL])⟩
  obtain ⟨cEL, lEL⟩ : ∃ c, U wEL = c • wEL := ⟨_, line_of (fun p => by
    rw [comm_prRlep hC hR, comm_prL1 hC hL]) proj_eL (by simp [wEL])⟩
  obtain ⟨cUL, lUL⟩ : ∃ c, U wUL = c • wUL := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR, comm_prL0 hC hL]) proj_uL (by simp [wUL])⟩
  obtain ⟨cDL, lDL⟩ : ∃ c, U wDL = c • wDL := ⟨_, line_of (fun p => by
    rw [comm_prRcol hC hR, comm_prL1 hC hL]) proj_dL (by simp [wDL])⟩
  obtain ⟨cNb, lNb⟩ : ∃ c, U wNuRbar = c • wNuRbar := ⟨_, line_of (fun p => by
    rw [comm_prGp hC hG, comm_prR0 hC hR, comm_prL2 hC hL]) proj_nuRbar (by simp [wNuRbar])⟩
  -- their unit factors
  have n1 := frobPairGen_single1
  have n2 := frobPairGen_single2
  have uNuR := norm_one_of_line hiso lNuR (n1 2 0)
  have uER := norm_one_of_line hiso lER (n1 3 0)
  have uUR := norm_one_of_line hiso lUR (n1 2 1)
  have uDR := norm_one_of_line hiso lDR (n1 3 1)
  have uNuL := norm_one_of_line hiso lNuL (n1 0 0)
  have uEL := norm_one_of_line hiso lEL (n1 1 0)
  have uUL := norm_one_of_line hiso lUL (n1 0 1)
  have uDL := norm_one_of_line hiso lDL (n1 1 1)
  have uNb := norm_one_of_line hiso lNb (n2 0 2)
  -- the edges
  have kNu := LinearMap.congr_fun h vNuR
  have kE := LinearMap.congr_fun h vER
  have kU := LinearMap.congr_fun h vUR
  have kD := LinearMap.congr_fun h vDR
  simp only [Module.End.mul_apply] at kNu kE kU kD
  rw [diracY_vNuR, map_add, cLinear_smul hC, cLinear_smul hC, lNuL, lNb, lNuR, cLinear_smul hD', diracY_vNuR]
    at kNu
  rw [diracY_vER, cLinear_smul hC, lEL, lER, cLinear_smul hD', diracY_vER] at kE
  rw [diracY_vUR, cLinear_smul hC, lUL, lUR, cLinear_smul hD', diracY_vUR] at kU
  rw [diracY_vDR, cLinear_smul hC, lDL, lDR, cLinear_smul hD', diracY_vDR] at kD
  have eNu := congrArg (fun p : HFGen => p.1 0 0) kNu
  have eR := congrArg (fun p : HFGen => p.2 0 2) kNu
  have eE := congrArg (fun p : HFGen => p.1 1 0) kE
  have eU := congrArg (fun p : HFGen => p.1 0 1) kU
  have eD := congrArg (fun p : HFGen => p.1 1 1) kD
  simp [wNuL, wNuRbar, wEL, wUL, wDL, single_apply] at eNu eR eE eU eD
  refine ⟨norm_eq_of_edge eNu uNuR uNuL, norm_eq_of_edge eE uER uEL, norm_eq_of_edge eU uUR uUL,
    norm_eq_of_edge eD uDR uDL, ?_⟩
  simpa using norm_eq_of_edge eR uNuR uNb

end Invariance

/-! ## §5  The moduli space -/

/-- ★★ **The moduli of `D(Y)`**: `D(Y)` and `D(Y')` are equivalent under the symmetries of the triple iff
`|Y_i| = |Y'_i|` for all five couplings. So the moduli space of one generation is `ℝ≥0⁵`, and the phases are
removable (prediction of 12-18, confirmed). -/
theorem diracY_equiv_iff (Y Y' : Yukawa) : DiracEquiv (diracY Y) (diracY Y') ↔ absY Y = absY Y' := by
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      norms_eq_of_intertwine hU.cLinear (fun p => hU.isometry p p) hU.commL hU.commR hU.commGamma h
    simp only [absY, h1, h2, h3, h4, h5]
  · intro hab
    set u : Fin 6 → ℂ := fun k => cis (removalAngles Y k) with hu_def
    set u' : Fin 6 → ℂ := fun k => cis (removalAngles Y' k) with hu'_def
    have hu : IsUnitPhase u := isUnitPhase_cis _
    have hu' : IsUnitPhase u' := isUnitPhase_cis _
    refine ⟨nodePhase (star u' * u), isTripleSym_nodePhase (hu'.conj.mul hu), LinearMap.ext fun p => ?_⟩
    simp only [Module.End.mul_apply]
    have e1 : nodePhase u (diracY Y p) = diracY (absY Y) (nodePhase u p) := by
      rw [← rotY_removal Y]; exact LinearMap.congr_fun (nodePhase_diracY hu Y) p
    have e2 : ∀ q, diracY (absY Y') q = nodePhase u' (diracY Y' (nodePhase (star u') q)) := fun q => by
      rw [nodePhase_diracY_star, rotY_removal]
    rw [← nodePhase_comp, e1, hab, e2, nodePhase_star_nodePhase hu', nodePhase_comp]

/-! ## §6  Vacuity witness: without `π`, more is identified -/

/-- The isospin swap `↑ ↔ ↓` on both chiralities: rows `0 ↔ 1`, `2 ↔ 3`. -/
noncomputable def sigmaSwap : HFBlock := single 0 1 1 + single 1 0 1 + single 2 3 1 + single 3 2 1

/-- `x ↦ σx` on particles, `y ↦ yσ` on antiparticles. -/
noncomputable def isoSwap : HFGen →ₗ[ℝ] HFGen := prodEnd (L (R := ℝ) sigmaSwap) (R_op (R := ℝ) sigmaSwap)

theorem sigmaSwap_conjTranspose : sigmaSwapᴴ = sigmaSwap := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaSwap, conjTranspose_apply, single_apply]

theorem sigmaSwap_mul_self : sigmaSwap * sigmaSwap = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaSwap, Matrix.mul_apply, Fin.sum_univ_four, single_apply, Matrix.one_apply]

/-- The row permutation of `sigmaSwap`. -/
def swap4 : Fin 4 → Fin 4 := ![1, 0, 3, 2]

theorem sigmaSwap_mul_apply (x : HFBlock) (i j : Fin 4) : (sigmaSwap * x) i j = x (swap4 i) j := by
  fin_cases i <;> simp [sigmaSwap, Matrix.mul_apply, Fin.sum_univ_four, single_apply, swap4, Matrix.add_apply]

theorem mul_sigmaSwap_apply (y : HFBlock) (i j : Fin 4) : (y * sigmaSwap) i j = y i (swap4 j) := by
  fin_cases j <;> simp [sigmaSwap, Matrix.mul_apply, Fin.sum_univ_four, single_apply, swap4, Matrix.add_apply]

/-- `isoSwap` swaps `ν ↔ e` and `u ↔ d` (with no Majorana term). -/
theorem isoSwap_diracY (nu e u d : ℂ) :
    isoSwap * diracY ⟨nu, e, u, d, 0⟩ = diracY ⟨e, nu, d, u, 0⟩ * isoSwap := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp only [Module.End.mul_apply, isoSwap, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sigmaSwap_mul_apply, mul_sigmaSwap_apply] <;>
    simp only [diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single, e31_eq_single,
      ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one] <;>
    fin_cases i <;> fin_cases j <;>
    simp [single_apply, swap4, sigmaSwap_mul_apply, mul_sigmaSwap_apply]

theorem isCLinearGen_isoSwap : IsCLinearGen isoSwap := fun p => by
  obtain ⟨x, y⟩ := p
  simp [isoSwap, L, R_op, Matrix.mul_smul, Matrix.smul_mul]

theorem frobPairGen_isoSwap (p q : HFGen) : frobPairGen (isoSwap p) (isoSwap q) = frobPairGen p q := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [frobPairGen, frobPair, isoSwap, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, conjTranspose_mul, sigmaSwap_conjTranspose]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc sigmaSwap, sigmaSwap_mul_self, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc, sigmaSwap_mul_self, Matrix.mul_one]

theorem isoSwap_swapJ : isoSwap * swapJ = swapJ * isoSwap := by
  refine LinearMap.ext fun p => ?_
  simp [isoSwap, L, R_op, conjTranspose_mul, sigmaSwap_conjTranspose]

theorem isoSwap_gammaMixGen : isoSwap * gammaMixGen = gammaMixGen * isoSwap := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [isoSwap, gammaMixGen, gammaF, L, R_op, chiralityMatrix, sigmaSwap, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four, single_apply]

/-- `isoSwap` does not commute with `π(ℂ_F)`: `λ = i` acts as `diag(i, −i)` on `(ν_R, e_R)`. -/
theorem isoSwap_not_comm_bimodL : isoSwap * bimodLCCM aI ≠ bimodLCCM aI * isoSwap := by
  intro h
  have := congrArg (fun p : HFGen => p.1 3 0) (LinearMap.congr_fun h vNuR)
  simp [isoSwap, bimodLCCM, L, R_op, aI, weakMat, sigmaSwap, vNuR, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_four, single_apply] at this
  exact absurd this (by norm_num [Complex.ext_iff])

/-- ★ **Vacuity witness.** `isoSwap` is a `ℂ`-linear isometric bijection commuting with `J` and `Γm`, and it
intertwines `D(1, 2, 0, 0, 0)` with `D(2, 1, 0, 0, 0)`. These two are not equivalent under the symmetries of the
triple (their moduli differ). The algebra condition is what separates them. -/
theorem moduli_need_algebra :
    isoSwap * diracY ⟨1, 2, 0, 0, 0⟩ = diracY ⟨2, 1, 0, 0, 0⟩ * isoSwap ∧
    IsCLinearGen isoSwap ∧ (∀ p q, frobPairGen (isoSwap p) (isoSwap q) = frobPairGen p q) ∧
    isoSwap * swapJ = swapJ * isoSwap ∧ isoSwap * gammaMixGen = gammaMixGen * isoSwap ∧
    isoSwap * bimodLCCM aI ≠ bimodLCCM aI * isoSwap ∧
    ¬ DiracEquiv (diracY ⟨1, 2, 0, 0, 0⟩) (diracY ⟨2, 1, 0, 0, 0⟩) := by
  refine ⟨isoSwap_diracY 1 2 0 0, isCLinearGen_isoSwap, frobPairGen_isoSwap, isoSwap_swapJ,
    isoSwap_gammaMixGen, isoSwap_not_comm_bimodL, ?_⟩
  rw [diracY_equiv_iff]
  intro h
  have := congrArg Yukawa.nu h
  simp [absY] at this

end Compatibility.NCG
