import CCM.FiniteDim.Gibbs

/-! # ModularFlow — the modular flow `σ_t = ρ^{it}·(·)·ρ^{−it}` on `Mₙ(ℂ)` (Layer T, session T1b)

Design: `FiniteDim_TomitaUmegaki_Map.md` §1 T1; `Prover_Job_Board` queue item 1's own text
("the first *actual* KMS instance in-tree: `σ_t = ρ^{it}·(·)·ρ^{−it}` on `Mₙ(ℂ)`").

**The gap this closes, stated precisely.** `Gibbs.lean` builds only the analytic *endpoint*
`modularConj ρ a = ρ a ρ⁻¹` and says so (`:26`, "deliberately not here: the flow
`σ_t = ρ^{it}·(·)·ρ^{−it}`"). `KMSDock.lean` then asserts in prose that `modularConj` "is the
modular endpoint `σ_{−i}` of the state" — a claim with **no referent**, because no `σ` existed.
`CondensedKMS`'s `isKMS` is a `Prop` stub for the same reason, and `KMSWindow` calls its twist
*declared*. This file constructs `σ` and proves the identification, turning that docstring into
`modularFlow_neg_I` — a theorem.

**Construction, and why it dodges the flagged obstacle.** `Gibbs.lean:26` also parks
`Matrix.PosDef.rpow` as "unconfirmed upstream", and it is genuinely absent at the pin (grepped:
the only `rpow` in the matrix files is scalar, in `Analysis/Matrix/Normed.lean`). It is not
needed. `ρ^{iz}` is built the same way `Matrix.IsHermitian.cfc` itself is — conjugating a diagonal
by `hρ.eigenvectorUnitary` — with a **ℂ-valued** function of the eigenvalues rather than a
ℝ-valued one, which is the only reason the `cfc` wrapper (typed `ℝ → ℝ`) cannot express it:

  `ρ^{iz} := conjStarAlgAut U (diagonal (fun i ↦ exp (z·i·log λᵢ)))`.

Taking the parameter **complex** rather than real is what makes the endpoint free: at `z = −i` the
phase `exp(−i·i·log λ) = exp(log λ) = λ` collapses the diagonal back to the spectrum, so
`modularPow hρ (−I) = ρ` is `spectral_theorem` and nothing more. Real `t` is then the unitary
locus, and `σ_{−i} = modularConj` is a corollary rather than a definition.

`conjStarAlgAut U` being a `StarAlgEquiv` supplies the group law, `σ_0 = id`, and the unitarity
transport by `map_mul`/`map_one`/`map_star` — no matrix computation survives into those proofs.

`[G]` **Liveness (§4).** A flow that is the identity would satisfy every theorem here vacuously,
and that is not a hypothetical: by §8's η-dial identity, `H = 0` ⟹ tracial Gibbs state ⟹
`σ ≡ id` ⟹ β invisible. `modularConj_ne_id` exhibits a state and an observable the flow actually
moves, on the `PhaseTransition.lean` "anti-dead-BRST" pattern. Without it this file is
`order_zero_general` with a modular vocabulary.
-/

namespace Compatibility.FiniteDim

open Matrix
open scoped ComplexOrder MatrixOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## 1. `ρ^{iz}` for positive definite `ρ` and complex `z` -/

/-- The spectral phase `λ ↦ exp(z·i·log λ)`. Real `z` gives modulus one; `z = −i` gives `λ`. -/
noncomputable def modularPhase (lam : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * Complex.I * (Real.log lam : ℂ))

/-- **`ρ^{iz}`** — the modular power, built by conjugating the diagonal of spectral phases, i.e.
exactly `Matrix.IsHermitian.cfc`'s construction with a ℂ-valued spectral function. -/
noncomputable def modularPow {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z : ℂ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hρ.isHermitian.eigenvectorUnitary
    (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) z)

@[simp] theorem modularPhase_zero (lam : ℝ) : modularPhase lam 0 = 1 := by
  simp [modularPhase]

theorem modularPhase_add (lam : ℝ) (z w : ℂ) :
    modularPhase lam (z + w) = modularPhase lam z * modularPhase lam w := by
  simp only [modularPhase, ← Complex.exp_add]
  ring_nf

/-- At `z = −i` the phase is the eigenvalue itself: `exp(−i·i·log λ) = exp(log λ) = λ`. -/
theorem modularPhase_neg_I {lam : ℝ} (h : 0 < lam) :
    modularPhase lam (-Complex.I) = (lam : ℂ) := by
  have : (-Complex.I) * Complex.I * (Real.log lam : ℂ) = (Real.log lam : ℂ) := by
    rw [neg_mul, Complex.I_mul_I]; ring
  rw [modularPhase, this, ← Complex.ofReal_exp, Real.exp_log h]

/-- Real time gives a phase of modulus one — the unitarity of `σ_t`. -/
theorem modularPhase_conj_mul {lam : ℝ} (t : ℝ) :
    star (modularPhase lam (t : ℂ)) * modularPhase lam (t : ℂ) = 1 := by
  show (starRingEnd ℂ) (modularPhase lam t) * modularPhase lam t = 1
  rw [modularPhase, ← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) ((t : ℂ) * Complex.I * (Real.log lam : ℂ))
      + (t : ℂ) * Complex.I * (Real.log lam : ℂ) = 0 := by
    simp [Complex.ext_iff]
  rw [this, Complex.exp_zero]

@[simp] theorem modularPow_zero {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) : modularPow hρ 0 = 1 := by
  rw [modularPow]
  simp only [modularPhase_zero, diagonal_one, map_one]

/-- **The group law** `ρ^{i(z+w)} = ρ^{iz}·ρ^{iw}` — `map_mul` through the conjugation
automorphism, once the diagonals are multiplied. -/
theorem modularPow_add {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z w : ℂ) :
    modularPow hρ (z + w) = modularPow hρ z * modularPow hρ w := by
  rw [modularPow, modularPow, modularPow, ← map_mul, diagonal_mul_diagonal]
  congr 1
  exact diagonal_eq_diagonal_iff.mpr fun i => modularPhase_add _ z w

/-- `ρ^{iz}` is invertible, with inverse `ρ^{−iz}`. -/
theorem modularPow_mul_neg {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    modularPow hρ z * modularPow hρ (-z) = 1 := by
  rw [← modularPow_add, add_neg_cancel, modularPow_zero]

theorem modularPow_neg_mul {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z : ℂ) :
    modularPow hρ (-z) * modularPow hρ z = 1 := by
  rw [← modularPow_add, neg_add_cancel, modularPow_zero]

/-- **`ρ^{i(−i)} = ρ`.** The analytic endpoint, and the whole reason the parameter is complex:
this is `spectral_theorem` after the phases collapse to the eigenvalues. -/
theorem modularPow_neg_I {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    modularPow hρ (-Complex.I) = ρ := by
  rw [modularPow]
  have hdiag : (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) (-Complex.I))
      = diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
    refine diagonal_eq_diagonal_iff.mpr fun i => ?_
    rw [modularPhase_neg_I (hρ.eigenvalues_pos i)]
    rfl
  rw [hdiag, ← hρ.isHermitian.spectral_theorem]

/-- Real time is the unitary locus: `ρ^{it}` is a unitary matrix. -/
theorem modularPow_mem_unitary {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (t : ℝ) :
    modularPow hρ (t : ℂ) ∈ unitary (Matrix n n ℂ) := by
  have hD : star (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) (t : ℂ))
      * (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) (t : ℂ)) = 1 := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    exact diagonal_eq_diagonal_iff.mpr fun i => modularPhase_conj_mul t
  have hD' : (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) (t : ℂ))
      * star (diagonal fun i => modularPhase (hρ.isHermitian.eigenvalues i) (t : ℂ)) = 1 := by
    rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    exact diagonal_eq_diagonal_iff.mpr fun i => by
      rw [mul_comm]; exact modularPhase_conj_mul t
  refine unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [modularPow, ← map_star, ← map_mul, hD, map_one]
  · rw [modularPow, ← map_star, ← map_mul, hD', map_one]

/-! ## 2. The flow itself -/

/-- **The modular flow `σ_z(a) = ρ^{iz} a ρ^{−iz}`**, with complex time so that the analytic
endpoint `z = −i` is a value of the same function rather than a separate definition. -/
noncomputable def modularFlow {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z : ℂ)
    (a : Matrix n n ℂ) : Matrix n n ℂ :=
  modularPow hρ z * a * modularPow hρ (-z)

@[simp] theorem modularFlow_zero {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (a : Matrix n n ℂ) :
    modularFlow hρ 0 a = a := by
  simp [modularFlow]

/-- **`σ` is a one-parameter group**: `σ_z ∘ σ_w = σ_{z+w}`. -/
theorem modularFlow_add {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z w : ℂ) (a : Matrix n n ℂ) :
    modularFlow hρ z (modularFlow hρ w a) = modularFlow hρ (z + w) a := by
  -- `-(z+w) = -w + -z`, in that order, so the trailing factors already sit as the proof needs
  have hneg : -(z + w) = -w + -z := by ring
  rw [modularFlow, modularFlow, modularFlow, modularPow_add hρ z w, hneg,
    modularPow_add hρ (-w) (-z)]
  noncomm_ring

/-- **`σ` acts by algebra automorphisms** — it is a flow *on the algebra*, not merely on states. -/
theorem modularFlow_mul {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (z : ℂ) (a b : Matrix n n ℂ) :
    modularFlow hρ z (a * b) = modularFlow hρ z a * modularFlow hρ z b := by
  simp only [modularFlow]
  rw [show modularPow hρ z * a * modularPow hρ (-z) * (modularPow hρ z * b * modularPow hρ (-z))
      = modularPow hρ z * a * (modularPow hρ (-z) * modularPow hρ z) * b * modularPow hρ (-z) from
    by noncomm_ring, modularPow_neg_mul, Matrix.mul_one]
  noncomm_ring

/-- **THE IDENTIFICATION: `σ_{−i} = modularConj`.**

`KMSDock.lean`'s docstring asserts that `modularConj (gibbs hH β)` "is the modular endpoint
`σ_{−i}` of the state"; `Gibbs.lean`'s §T1 calls `modularConj` "the modular flow's analytic
endpoint". Both were prose about a `σ` that did not exist. This is that sentence, proved. -/
theorem modularFlow_neg_I {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (a : Matrix n n ℂ) :
    modularFlow hρ (-Complex.I) a = modularConj ρ a := by
  have hinv : modularPow hρ (-(-Complex.I)) = ρ⁻¹ := by
    have h := modularPow_neg_mul hρ (-Complex.I)
    rw [modularPow_neg_I hρ] at h
    exact inv_eq_left_inv h ▸ rfl
  rw [modularFlow, modularPow_neg_I hρ, hinv, modularConj]

/-! ## 3. The Gibbs state is KMS for the constructed flow

`trace_kms` (T2) is already proved against `modularConj`. With §2's identification it becomes a
statement about `σ`, which is what "the twist is *constructed*, not declared" means. -/

/-- **The KMS identity at the constructed flow**: `φ(ab) = φ(b·σ_{−i}(a))` for `φ = Tr(ρ ·)`. -/
theorem trace_kms_modularFlow {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) (a b : Matrix n n ℂ) :
    stateOf ρ (a * b) = stateOf ρ (b * modularFlow hρ (-Complex.I) a) := by
  rw [modularFlow_neg_I hρ a]
  exact trace_kms (Matrix.isUnit_iff_isUnit_det _ |>.mp hρ.isUnit) a b

/-- The Gibbs state is KMS for **its own** constructed modular flow. This is the finite-dimensional
instance queue item 1 asked for: a genuine `σ_t`, and a state that is KMS with respect to it. -/
theorem gibbs_trace_kms_modularFlow [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (a b : Matrix n n ℂ) :
    stateOf (gibbs hH β) (a * b)
      = stateOf (gibbs hH β) (b * modularFlow (gibbs_posDef hH β) (-Complex.I) a) :=
  trace_kms_modularFlow (gibbs_posDef hH β) a b

/-! ## 4. Liveness `[G]` — the flow is not the identity

Everything above is satisfied by `σ ≡ id` (take `ρ = 1`). That degenerate case is *live* here, not
hypothetical: §8's η-dial identity says a genuinely unitary recurrence forces `H = 0`, hence a
tracial Gibbs state, hence `σ ≡ id` and an invisible `β`. So the discriminating witness is
required, on the `PhaseTransition.lean` anti-dead-BRST pattern. -/

/-- A positive definite `2×2` state with distinct eigenvalues. -/
theorem posDef_diag_one_two : (diagonal ![(1 : ℂ), 2]).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- **A fixed point of the flow is an element commuting with `ρ`.** Stating the witness this way
keeps `ρ⁻¹` out of the computation entirely: `σ_{−i}(a) = a` multiplied through by `ρ` is just
`ρa = aρ`, so the discriminating check is a product of two literal matrices. -/
theorem commute_of_modularConj_eq_self {ρ a : Matrix n n ℂ} (hρ : ρ.PosDef)
    (h : modularConj ρ a = a) : ρ * a = a * ρ := by
  have hu : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det _).mp hρ.isUnit
  calc ρ * a = ρ * a * (ρ⁻¹ * ρ) := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = modularConj ρ a * ρ := by rw [modularConj]; noncomm_ring
    _ = a * ρ := by rw [h]

/-- **The modular flow genuinely moves an observable.** With `ρ = diag(1,2)` and `a = e₀₁`,
`ρa` and `aρ` differ at entry `(0,1)` (`1` versus `2`), so `a` is not fixed. Hence `σ` is not the
identity flow and every theorem above has discriminating content. -/
theorem modularConj_ne_id :
    modularConj (diagonal ![(1 : ℂ), 2]) !![0, 1; 0, 0] ≠ !![(0 : ℂ), 1; 0, 0] := by
  intro h
  have h01 := congrFun (congrFun (commute_of_modularConj_eq_self posDef_diag_one_two h) 0) 1
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h01
  norm_num at h01

/-- Consequently the constructed flow is not trivial either — the `σ_{−i}` of §2 moves the same
observable, by `modularFlow_neg_I`. -/
theorem modularFlow_ne_id :
    modularFlow posDef_diag_one_two (-Complex.I) !![0, 1; 0, 0] ≠ !![(0 : ℂ), 1; 0, 0] := by
  rw [modularFlow_neg_I]
  exact modularConj_ne_id

/-! ## 5. β is the rate — modular time versus Hamiltonian time

`matLog_gibbs` says `log ρ_β = −β·H − (log Z)·1`, so `ρ_β^{it} = exp(−i(βt)H)` up to a scalar
phase that cancels under conjugation: **the modular flow of the Gibbs state and the Hamiltonian
evolution are the same flow, with the clock rescaled by β.** That gives β a referent neither
`KMSBridge.invTemp τ = τ.im` nor `Training_Dynamics_Spec`'s `β ∝ B/η` supplies — β is the *step
size* of the recurrence, which is the form an implementation actually exposes.

The construction below stays inside `H`'s eigenbasis throughout. `gibbs` is a `cfc` **of `H`**
(`Gibbs.lean:55`), so `e^{−iwH}` and the Gibbs state are built from the *same* `eigenvectorUnitary`
and no two-eigenbasis transport is needed — the cost that made `trace_cfc_mul_cfc` the expensive
part of S3 simply does not arise here.

`[D]` **Scope, stated rather than blurred.** What is proved is the identity at the *analytic
endpoint*, which is where the KMS content sits. The all-real-times statement
`modularFlow ρ_β t = hamFlow hH (βt)` additionally needs `modularPow (gibbs …)` — defined through
`gibbs`'s own `eigenvectorUnitary` — transported into `H`'s, i.e. exactly the eigenbasis-choice
lemma this section is built to dodge. Endpoint first; the all-times version is a separate step.
**Done 2026-10-15** in `ModularFlowAllTimes.lean` (`modularFlow_gibbs_eq_hamFlow_all`), with no eigenbasis
lemma: a spectral function is a Lagrange polynomial in the matrix, hence basis-free. -/

/-- The Hamiltonian spectral phase `μ ↦ exp(−i·w·μ)`. -/
noncomputable def hamPhase (mu : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-Complex.I * w * (mu : ℂ))

/-- **`e^{−iwH}`** — the Hamiltonian evolution, complex time, built in `H`'s eigenbasis. At real
`w` it is unitary; at `w = −iβ` it is the unnormalised Gibbs operator `e^{−βH}`. -/
noncomputable def hamPow {H : Matrix n n ℂ} (hH : H.IsHermitian) (w : ℂ) : Matrix n n ℂ :=
  Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
    (diagonal fun i => hamPhase (hH.eigenvalues i) w)

@[simp] theorem hamPhase_zero (mu : ℝ) : hamPhase mu 0 = 1 := by simp [hamPhase]

theorem hamPhase_add (mu : ℝ) (w v : ℂ) :
    hamPhase mu (w + v) = hamPhase mu w * hamPhase mu v := by
  simp only [hamPhase, ← Complex.exp_add]
  ring_nf

@[simp] theorem hamPow_zero {H : Matrix n n ℂ} (hH : H.IsHermitian) : hamPow hH 0 = 1 := by
  rw [hamPow]
  simp only [hamPhase_zero, diagonal_one, map_one]

theorem hamPow_add {H : Matrix n n ℂ} (hH : H.IsHermitian) (w v : ℂ) :
    hamPow hH (w + v) = hamPow hH w * hamPow hH v := by
  rw [hamPow, hamPow, hamPow, ← map_mul, diagonal_mul_diagonal]
  congr 1
  exact diagonal_eq_diagonal_iff.mpr fun i => hamPhase_add _ w v

theorem hamPow_mul_neg {H : Matrix n n ℂ} (hH : H.IsHermitian) (w : ℂ) :
    hamPow hH w * hamPow hH (-w) = 1 := by
  rw [← hamPow_add, add_neg_cancel, hamPow_zero]

/-- **At imaginary time `−iβ` the evolution is the unnormalised Gibbs operator**: the phase
`exp(−i·(−iβ)·μ) = exp(−βμ)` is real and positive. This is the bridge, and it is an equality of
two `conjStarAlgAut`s of the *same* unitary. -/
theorem hamPow_neg_I_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    hamPow hH (-Complex.I * (β : ℂ)) = cfc (fun x : ℝ => Real.exp (-β * x)) H := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, hamPow]
  congr 1
  refine diagonal_eq_diagonal_iff.mpr fun i => ?_
  have hI : -Complex.I * (-Complex.I * (β : ℂ)) = -(β : ℂ) := by
    have h2 : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
    calc -Complex.I * (-Complex.I * (β : ℂ)) = ((-Complex.I) * (-Complex.I)) * (β : ℂ) := by ring
      _ = -(β : ℂ) := by rw [h2]; ring
  rw [hamPhase, hI]
  show Complex.exp (-(β : ℂ) * (hH.eigenvalues i : ℂ)) = ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- The Gibbs state is the imaginary-time evolution, normalised. -/
theorem gibbs_eq_smul_hamPow [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbs hH β = (Z hH β)⁻¹ • hamPow hH (-Complex.I * (β : ℂ)) := by
  rw [hamPow_neg_I_mul, gibbs]

/-- **The Hamiltonian flow** `a ↦ e^{−iwH} a e^{iwH}`. -/
noncomputable def hamFlow {H : Matrix n n ℂ} (hH : H.IsHermitian) (w : ℂ)
    (a : Matrix n n ℂ) : Matrix n n ℂ :=
  hamPow hH w * a * hamPow hH (-w)

/-- **β IS THE RATE.** One unit of *modular* time for the Gibbs state at inverse temperature `β`
is `β` units of *Hamiltonian* time:

  `σ^{ρ_β}_{−i} = σ^{H}_{−iβ}`.

The normalisation `Z` drops out because a scalar cancels against its own inverse under
conjugation — which is why the free-energy constant in `matLog_gibbs` never reaches the flow. -/
theorem modularFlow_gibbs_eq_hamFlow [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (β : ℝ) (a : Matrix n n ℂ) :
    modularFlow (gibbs_posDef hH β) (-Complex.I) a
      = hamFlow hH (-Complex.I * (β : ℂ)) a := by
  have hZ : (Z hH β) ≠ 0 := Z_ne_zero hH β
  have hEE : hamPow hH (-Complex.I * (β : ℂ)) * hamPow hH (-(-Complex.I * (β : ℂ))) = 1 :=
    hamPow_mul_neg hH _
  have hinv : (gibbs hH β)⁻¹ = (Z hH β) • hamPow hH (-(-Complex.I * (β : ℂ))) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [gibbs_eq_smul_hamPow hH β, smul_mul_smul_comm, hEE, inv_mul_cancel₀ hZ]
    exact one_smul ℝ 1
  rw [modularFlow_neg_I, modularConj, hinv, gibbs_eq_smul_hamPow hH β, hamFlow]
  simp only [smul_mul_assoc, mul_smul_comm]
  exact smul_inv_smul₀ hZ _

/-- **The textbook KMS condition, at inverse temperature β, for the Hamiltonian dynamics**:
`φ(ab) = φ(b · σ^H_{−iβ}(a))` for `φ = Tr(ρ_β ·)`.

This is the statement queue item 1 was actually after. `gibbs_trace_kms_modularFlow` says the
Gibbs state is KMS for *its own* modular flow — true, but the flow was indexed by the state. Here
the flow is indexed by `H` alone and **β appears only as the imaginary time**, which is where the
physics puts it and where an implementation would read it off. -/
theorem gibbs_kms_hamFlow [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (a b : Matrix n n ℂ) :
    stateOf (gibbs hH β) (a * b)
      = stateOf (gibbs hH β) (b * hamFlow hH (-Complex.I * (β : ℂ)) a) := by
  rw [← modularFlow_gibbs_eq_hamFlow hH β a]
  exact gibbs_trace_kms_modularFlow hH β a b

end Compatibility.FiniteDim
