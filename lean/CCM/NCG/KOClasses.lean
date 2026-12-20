import CCM.NCG.KOPairing
import CCM.Fuzzy.OrderOne

/-! # `K₀` classes at level 1: the KO-6 pairing is a Murray–von Neumann invariant

Follows `KOPairing.lean`, whose `[G]` list left two `K₀` items open: that `pairing` is well defined on `K₀`
classes, and that `e₁, e₂, f₃` generate `K₀(A_F)`. This file establishes the first at level 1, with what
exists at our pin (Brody 12-19: "for what exists, to get something established"; a pin update is a
possible later goal).

**What exists elsewhere, not imported** (`memory/reference_operator_k_theory_lean_2026-12-19.md`): Tau Ceti
has Murray–von Neumann equivalence and the projection monoid `V(R)` for any star ring, with
`ProjectionMonoid.lift` for MvN-invariant functions, at Lean v4.37. Mathlib has no operator `K`-theory at
our pin or on master. The definition below follows the same projection picture, written at v4.29.1.

**Proved** `[LB]` (standard axioms):
* `MvN p q`: `p = v* v`, `q = v v*`, in any star ring.
* `wF a = tr(χ π_weak(a))` and `cF a = tr(π_colour(a))` are traces on `A_F` (`wF_mul_comm`, `cF_mul_comm`;
  `wF` because `χ` commutes with `π_weak`, which is the evenness of `A_F` for `Γm`), hence MvN-invariant
  (`wF_mvn`, `cF_mvn`).
* `pairing_eq_wc`: `⟨e, f⟩ = w(e) c̄(f) − c(e) w̄(f)`.
* ★ `pairing_mvn_left`, `pairing_mvn_right`: the pairing is invariant under MvN equivalence in either slot.
  `[VW]` `mvn_witness`: `f₃ ≠ f₃'` are MvN-equivalent, so the invariance identifies distinct projections.
* `wF_eq`, `cF_eq`: `w(a) = 2 Re q − 2 Re λ`, `c(a) = λ + tr m` for `a = (λ, q, m)`.
* ★ `pairing_selfAdjoint`: on self-adjoint `e, f` the pairing is `Σᵢⱼ kvec e i · pairMat i j · conj (kvec f j)`
  with `kvec a = (λ, Re q, tr m)`. So `pairMat` (`pairing_gen`) is the pairing on every projection of
  `A_F`, not only its values on the generators.
* `proj_parts`: a projection's `ℂ` and `ℍ` parts are `0` or `1` (both division rings), and its colour part
  is idempotent. So on projections `kvec = (0 or 1, 0 or 1, tr p₃)`, the `K₀` coordinates.

`[G]` **Not claimed.**
* Level 1 only: projections of `A_F` itself and MvN within `A_F`. `K₀` needs matrices over `A_F`
  (stabilisation) and the Grothendieck group; neither is here.
* That `e₁, e₂, f₃` generate `K₀(A_F)` remains CCM's Prop 2.29 `[∥]`. The missing steps are (i) for `M₃(ℂ)`,
  equal trace ⇒ MvN-equivalent (**done 12-19**: `mvn_of_trace_eq`, `mvn_iff_coords` in `KOSpectral.lean`),
  and (ii) `V(M_n(ℍ)) ≃ ℕ` by `ℍ`-rank. **Both done 12-19:** (ii) by rank-one peeling with no spectral theorem
  (`PeelRank.lean`), stabilisation and the Grothendieck group in `ProjMonoid.lean`, and `K₀(A_F) ≃+ ℤ³` with basis
  `[e₁], [e₂], [f₃]` in `K0AF.lean` (`coordsK0Equiv`, `K0basis_apply`), where the pairing also descends to `K₀`
  (`pairingK0_level1`, `jointly_nondegenerate_K0`).
* `K₀(A_F)` here is that of a **real** algebra (`KO₀`, `ℤ³`). Tau Ceti's and PaperLib's `K₀` are complex,
  and the complexification has `K₀ = ℤ⁵`.
-/

open Matrix

namespace Compatibility.NCG.KOPairing

/-- Murray–von Neumann equivalence in a star ring: `p = v* v` and `q = v v*`. -/
def MvN {R : Type*} [Mul R] [Star R] (p q : R) : Prop := ∃ v : R, star v * v = p ∧ v * star v = q

/-- The weak functional `w(a) = tr(χ π_weak(a))` and the colour functional `c(a) = tr(π_colour(a))`. -/
noncomputable def wF (a : AFinite) : ℂ := (chiralityMatrix * piWeak a).trace
noncomputable def cF (a : AFinite) : ℂ := (piColour a).trace

theorem chirality_comm_weakMat (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    chiralityMatrix * weakMat l q = weakMat l q * chiralityMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, weakMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem wF_mul_comm (a b : AFinite) : wF (a * b) = wF (b * a) := by
  have hc := chirality_comm_weakMat a.1 (quatM2 a.2.1)
  simp only [wF, map_mul, piWeak_apply] at *
  rw [← mul_assoc, hc, mul_assoc, Matrix.trace_mul_comm, mul_assoc]

theorem cF_mul_comm (a b : AFinite) : cF (a * b) = cF (b * a) := by
  simp only [cF, map_mul]; exact Matrix.trace_mul_comm _ _

theorem wF_mvn {p q : AFinite} (h : MvN p q) : wF p = wF q := by
  obtain ⟨v, rfl, rfl⟩ := h; exact wF_mul_comm _ _

theorem cF_mvn {p q : AFinite} (h : MvN p q) : cF p = cF q := by
  obtain ⟨v, rfl, rfl⟩ := h; exact cF_mul_comm _ _

theorem chiralityMatrix_conjTranspose : chiralityMatrixᴴ = chiralityMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, Matrix.conjTranspose_apply]

/-- The closed form of CCM's pairing: `⟨e, f⟩ = w(e) c̄(f) − c(e) w̄(f)`. -/
theorem pairing_eq_wc (e f : AFinite) : pairing e f = wF e * star (cF f) - cF e * star (wF f) := by
  rw [pairing_eq, wF, cF, wF, cF, Matrix.trace_conjTranspose]
  have : ((piWeak f)ᴴ * -chiralityMatrix).trace = -star ((chiralityMatrix * piWeak f).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, chiralityMatrix_conjTranspose,
      Matrix.mul_neg, Matrix.trace_neg]
  rw [this]; ring

/-- ★ The pairing is invariant under Murray–von Neumann equivalence, in either slot. -/
theorem pairing_mvn_left {p q : AFinite} (h : MvN p q) (f : AFinite) : pairing p f = pairing q f := by
  rw [pairing_eq_wc, pairing_eq_wc, wF_mvn h, cF_mvn h]

theorem pairing_mvn_right (e : AFinite) {p q : AFinite} (h : MvN p q) : pairing e p = pairing e q := by
  rw [pairing_eq_wc, pairing_eq_wc, wF_mvn h, cF_mvn h]

/-- The `K₀` coordinates of an element of `A_F`: the `ℂ` entry, the real part of the quaternion, the
colour trace. On projections they are `(0 or 1, 0 or 1, tr p₃)`. -/
noncomputable def kvec (a : AFinite) : Fin 3 → ℂ := ![a.1, ((a.2.1).re : ℂ), (a.2.2).trace]

theorem quatM2_trace (q : Quaternion ℝ) : (quatM2 q).trace = 2 * (q.re : ℂ) := by
  rw [quatM2_apply]
  simp [Matrix.trace_fin_two, qI, qJ, qK, Algebra.algebraMap_eq_smul_one]
  ring

theorem wF_eq (a : AFinite) : wF a = 2 * ((a.2.1).re : ℂ) - (a.1 + star a.1) := by
  simp only [wF, piWeak_apply]
  rw [show chiralityMatrix * weakMat a.1 (quatM2 a.2.1) = weakMat (-a.1) (quatM2 a.2.1) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, weakMat, Matrix.mul_apply,
      Fin.sum_univ_four]]
  have h := quatM2_trace a.2.1
  simp only [Matrix.trace_fin_two] at h
  simp [Matrix.trace, Matrix.diag, weakMat, Fin.sum_univ_four, ← h]
  ring

theorem cF_eq (a : AFinite) : cF a = a.1 + (a.2.2).trace := by
  simp [cF, Matrix.trace, Matrix.diag, colourMat, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- ★ On every self-adjoint element of `A_F` the pairing is the form `pairMat` on the coordinates
`kvec`: the generator matrix of `pairing_gen` is the whole pairing, not just its values on `e₁, e₂, f₃`. -/
theorem pairing_selfAdjoint (e f : AFinite) (he : star e = e) (hf : star f = f) :
    pairing e f = ∑ i, ∑ j, kvec e i * (pairMat i j : ℂ) * star (kvec f j) := by
  have he1 : star e.1 = e.1 := congrArg Prod.fst he
  have hf1 : star f.1 = f.1 := congrArg Prod.fst hf
  have hf1' : (starRingEnd ℂ) f.1 = f.1 := hf1
  rw [pairing_eq_wc, wF_eq, wF_eq, cF_eq, cF_eq, he1, hf1]
  simp [kvec, pairMat, Fin.sum_univ_three, Complex.conj_ofReal, hf1']
  ring

/-- A projection of `A_F` has its `ℂ` and `ℍ` parts in `{0, 1}` (both are division rings) and a
projection as its colour part. -/
theorem proj_parts {p : AFinite} (hp : IsIdempotentElem p) :
    (p.1 = 0 ∨ p.1 = 1) ∧ (p.2.1 = 0 ∨ p.2.1 = 1) ∧ IsIdempotentElem p.2.2 := by
  have h1 : IsIdempotentElem p.1 := congrArg (fun x : AFinite => x.1) hp
  have h2 : IsIdempotentElem p.2.1 := congrArg (fun x : AFinite => x.2.1) hp
  have h3 : IsIdempotentElem p.2.2 := congrArg (fun x : AFinite => x.2.2) hp
  exact ⟨IsIdempotentElem.iff_eq_zero_or_one.mp h1, IsIdempotentElem.iff_eq_zero_or_one.mp h2, h3⟩

/-- A second minimal colour idempotent. -/
noncomputable def f3' : AFinite := (0, 0, Matrix.single 1 1 1)

/-- `[VW]` MvN invariance is not vacuous: `f₃ ≠ f₃'`, yet they are MvN-equivalent through
`v = (0, 0, E₁₀)`, so `pairing_mvn_left` identifies their pairings. -/
theorem mvn_witness : MvN f3 f3' ∧ f3 ≠ f3' := by
  refine ⟨⟨(0, 0, Matrix.single 1 0 1), ?_, ?_⟩, ?_⟩
  · refine Prod.ext (by simp [f3]) (Prod.ext (by simp [f3]) ?_)
    show star (Matrix.single 1 0 (1 : ℂ)) * Matrix.single 1 0 1 = Matrix.single 0 0 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · refine Prod.ext (by simp [f3']) (Prod.ext (by simp [f3']) ?_)
    show Matrix.single 1 0 (1 : ℂ) * star (Matrix.single 1 0 1) = Matrix.single 1 1 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · intro h
    have := congrArg (fun x : AFinite => x.2.2 0 0) h
    simp [f3, f3', Matrix.single_apply] at this

end Compatibility.NCG.KOPairing
