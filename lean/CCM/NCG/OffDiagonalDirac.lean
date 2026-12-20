import CCM.NCG.Doubling

/-! # The off-diagonal Dirac witness — the blocker, cleared

`RealStructure.lean` left the strand with a real obstruction, and it was **not** that order-one
failed for the inhabited Dirac candidate. It was that order-one held **for free**: the only
inhabited `IsDiracCandidate` was `L yukawaBlockSym`, a *left multiplication*, and
`isOrderOne_of_leftMul` says every left multiplication is order-one at zero cost. The axiom
constrained nothing about it. Vacuity here meant *no discriminating power*, not falsity.

The measured picture (`Formalization/computations/ncg_twist_codimension_RESULTS.md`), in
`End_ℝ(M₄(ℂ))` of dimension 1024:

| condition | solution dim | codim | ∩ span(L ∪ R) |
|---|---:|---:|---:|
| `IsOrderOne` | 244 | 780 | **62 — all of it** |
| `IsTwistOne₁₂` | 156 | 868 | **0** |

Order-one contains *every* left and right multiplication — which is exactly why the naive candidate
was vacuous, since the freeness class is precisely what one builds first. The twisted condition
contains **none**, and is still 156-dimensional. So on the twisted block, "not a left
multiplication" comes **by construction rather than by search**.

This file lands the witness. `[G]` The dimension counts above are a *computation*, recorded for
motivation; nothing below depends on them. Everything here is proved.

`[D]` **Why `mulLeftRight (e00, e00)`.** The computed solution space was searched for its simplest
element: all witnesses with `B² ≠ 0` turned out to be **simple tensors** `x ↦ u x v`, and the
cleanest has `u = v = e00` — a matrix already in the tree (`RealStructure` §5). So the witness is
expressible in the strand's existing idiom, `LinearMap.mulLeftRight`, rather than as an opaque
`32 × 32` array.

`[G]` **Why the twisted condition actually holds here**, in one sentence, because the proof below is
computational and the reason is not visible in it: `e00 * x * e00` funnels everything through the
`(0,0)` slot, so the operator depends on `x` only through row `0` and lands only in column `0`; and
`piColour` acts on **both** that row and that column by the *same scalar* `λ` — the lepton slot.
Left-multiplying `x` and right-multiplying the output therefore contribute the identical factor, and
the outer twist cancels. The colour leg's blindness is doing the work, again.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The doubled grading `diag(γ_F, −γ_F)` -/

/-- The grading on the doubled carrier. `[D]` The sign on the second summand is **not** a convention
choice here: the computation found that under `diag(γ_F, γ_F)` every exact witness of the twisted
condition squares to zero, failing `IsDiracCandidate.sq_ne_zero`, while under `diag(γ_F, −γ_F)` six
of forty-eight do not. **Nondegeneracy selects the grading**, and it selects the physically standard
Connes–Chamseddine one.

`[G]` **CORRECTED 2026-10-03 (A2 grading enumeration, `FiniteDim_Model_Construction` §2d).** The
selection claim above compared only `diag(γ, ±γ)`. Over the 8 left/right candidates, **6 are
nondegenerate**, so nondegeneracy does not select. Worse, `gammaGen` is even only for the
*diagonal* double, **not** for the CC double that `IsOrderOneOpp` uses
(`DoubledKO.not_commute_gammaGen_bimodROpp`). The grading consistent with the CC double is
`DoubledKO.gammaMixGen` (`gammaMix_even_gammaGen_not`). That is the grading the model uses from
2026-10-03; this definition is kept because the existing theorems are stated against it. -/
noncomputable def gammaGen : HFGen →ₗ[ℝ] HFGen := prodEnd gammaF (-gammaF)

/-- Oddness with respect to the doubled grading. -/
def IsOddGen (D : HFGen →ₗ[ℝ] HFGen) : Prop := gammaGen * D + D * gammaGen = 0

/-- ★ **For an off-diagonal operator the doubled oddness is a COMMUTATOR condition**, not an
anticommutator. That is the whole difference the sign in `gammaGen` makes: `γ` meets `B` from the
left on the first summand and from the right on the *negated* second, so the two terms subtract. -/
theorem isOddGen_offDiag_iff (B C : HFBlock →ₗ[ℝ] HFBlock) :
    IsOddGen (mk4 0 B C 0) ↔ ringCommutator gammaF B = 0 ∧ ringCommutator C gammaF = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => fun x : HFBlock => (T (0, x)).1) h
    have h2 := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => fun x : HFBlock => (T (x, 0)).2) h
    constructor
    · refine LinearMap.ext fun x => ?_
      have := congrFun h1 x
      simpa [gammaGen, prodEnd, ringCommutator] using this
    · refine LinearMap.ext fun x => ?_
      have := congrFun h2 x
      simpa [gammaGen, prodEnd, ringCommutator, sub_eq_neg_add] using this
  · rintro ⟨hB, hC⟩
    refine LinearMap.ext fun p => ?_
    have hB' := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T p.2) hB
    have hC' := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T p.1) hC
    simp only [ringCommutator, LinearMap.sub_apply, LinearMap.zero_apply,
      Module.End.mul_apply] at hB' hC'
    refine Prod.ext ?_ ?_ <;>
      simp [gammaGen, prodEnd, sub_eq_zero.mp hB', sub_eq_zero.mp hC']

/-! ## §2  The witness -/

/-- **The off-diagonal Dirac witness**: `x ↦ e00 * x * e00`. Entries in `{0, 1}`.

`[G]` **CORRECTED 2026-10-03 (`computations/ncg_lepton_block_audit.py`; build plan §2e).** Renamed from
`yukawaOffDiag`: this is **not a Yukawa term**. `e₀₀` is the `(↑L, lepton)` slot, so the map couples `ν_L ↔ ν̄_L`:
a left-handed Majorana mass, which the Standard Model forbids (weak isospin 1). Under the full
Connes–Chamseddine–Marcolli conditions (order-one for CCM's `π = (L w, L c)`, `π° = (R c, R w)`;
`[D, ℂ_F] = 0`; `JD = DJ`; odd for `Γm`) it is excluded, and the off-diagonal block is exactly
`ν_R ↔ ν̄_R`. The theorems about this witness stay true. Its physical reading does not. -/
noncomputable def majoranaLH_offDiag : HFBlock →ₗ[ℝ] HFBlock :=
  LinearMap.mulLeftRight ℝ (e00, e00)

@[simp] theorem majoranaLH_offDiag_apply (x : HFBlock) : majoranaLH_offDiag x = e00 * x * e00 := rfl

theorem e00_mul_e00 : e00 * e00 = e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, Matrix.mul_apply, Fin.sum_univ_four]

/-- `[VW]` **Nondegenerate.** The witness is idempotent, hence certainly not square-zero — this is
the clause that separated the two grading conventions. -/
theorem majoranaLH_offDiag_sq : majoranaLH_offDiag * majoranaLH_offDiag = majoranaLH_offDiag := by
  refine LinearMap.ext fun x => ?_
  show e00 * (e00 * x * e00) * e00 = e00 * x * e00
  rw [← mul_assoc, ← mul_assoc, e00_mul_e00, mul_assoc, mul_assoc, e00_mul_e00, mul_assoc]

theorem majoranaLH_offDiag_ne_zero : majoranaLH_offDiag ≠ 0 := by
  intro h
  have hx := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T e00) h
  simp only [majoranaLH_offDiag_apply, LinearMap.zero_apply] at hx
  rw [e00_mul_e00, e00_mul_e00] at hx
  have := congrFun (congrFun hx 0) 0
  simp [e00] at this

theorem majoranaLH_offDiag_sq_ne_zero : majoranaLH_offDiag * majoranaLH_offDiag ≠ 0 := by
  rw [majoranaLH_offDiag_sq]; exact majoranaLH_offDiag_ne_zero

/-- ★ **It commutes with `γ_F`** — the doubled-oddness condition of §1, for the standard grading. -/
theorem ringCommutator_gammaF_majoranaLH_offDiag : ringCommutator gammaF majoranaLH_offDiag = 0 := by
  refine LinearMap.ext fun x => ?_
  show chiralityMatrix * (e00 * x * e00) - e00 * (chiralityMatrix * x) * e00 = 0
  have h : chiralityMatrix * e00 = e00 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  have h' : e00 * chiralityMatrix = e00 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc e00 chiralityMatrix x, h', sub_self]

/-- `[LB]` **Not a left multiplication** — the property the whole exercise exists to secure.
`L yukawaBlockSym` failed exactly here: `isOrderOne_of_leftMul` made its order-one free. -/
theorem majoranaLH_offDiag_ne_leftMul (d : HFBlock) : majoranaLH_offDiag ≠ L (R := ℝ) d := by
  intro h
  have h1 := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T 1) h
  simp only [majoranaLH_offDiag_apply, L, LinearMap.mulLeft_apply, mul_one, one_mul] at h1
  rw [e00_mul_e00] at h1
  have h2 := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T (Matrix.single 0 1 (1 : ℂ))) h
  simp only [majoranaLH_offDiag_apply, L, LinearMap.mulLeft_apply, ← h1] at h2
  have := congrFun (congrFun h2 0) 1
  simp [e00, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply] at this

/-! ## §3  The twisted order-one condition -/

/-- `[LB]` **The one structural fact the proof needs.** `piColour` acts on the lepton slot by a
scalar, so `e00` absorbs it identically from either side. This is `piColour`'s blindness — the same
property that made it half of the order-one test configuration — doing the work a third time. -/
theorem e00_mul_piColour (b : AFinite) :
    e00 * piColour b = (piColour b 0 0) • e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e00, piColour, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- ★★ **THE THEOREM.** The witness satisfies the twisted off-diagonal order-one condition on the
`A ⊕ A°` double. Combined with §2 this is a `D` that is odd, nondegenerate, order-one **and not a
left multiplication** — every obligation at once, which no previously inhabited candidate met.

The proof is four rewrites of one lemma: with `c = (piColour b) 0 0`, each of the four terms picks
up exactly the factor `c`, and they cancel in pairs. -/
theorem isTwistOne₁₂_majoranaLH_offDiag : IsTwistOne₁₂ piWeak piColour majoranaLH_offDiag := by
  intro a b
  refine LinearMap.ext fun x => ?_
  simp only [twistCommutator, LinearMap.sub_apply, Module.End.mul_apply,
    majoranaLH_offDiag_apply, bimodL, bimodR, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.zero_apply]
  have he := e00_mul_piColour b
  set c := (piColour b) 0 0 with hc
  have hL : ∀ y : HFBlock, e00 * (piColour b * y) = c • (e00 * y) := by
    intro y; rw [← mul_assoc, he, smul_mul_assoc]
  simp only [sub_mul, mul_assoc, he, hL, mul_smul_comm, smul_mul_assoc]
  abel

/-- The mirror absorption: `piColour` is absorbed by `e00` from the **left** by the same scalar. -/
theorem piColour_mul_e00 (b : AFinite) :
    piColour b * e00 = (piColour b 0 0) • e00 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e00, piColour, colourMat, Matrix.mul_apply, Fin.sum_univ_four]

/-- The `(2,1)` mirror of the main theorem. `[G]` It is needed and not free: the doubled operator's
`(2,1)` block is `B†`, and `majoranaLH_offDiag` is `frobPair`-self-adjoint (`e00` is Hermitian and the
trace is cyclic), so the same operator has to satisfy *both* twisted conditions. -/
theorem isTwistOne₂₁_majoranaLH_offDiag : IsTwistOne₂₁ piWeak piColour majoranaLH_offDiag := by
  intro a b
  refine LinearMap.ext fun x => ?_
  simp only [twistCommutator, LinearMap.sub_apply, Module.End.mul_apply,
    majoranaLH_offDiag_apply, bimodL, bimodR, L, R_op, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.zero_apply]
  have he := piColour_mul_e00 b
  set c := (piColour b) 0 0 with hc
  have hR : ∀ y : HFBlock, piColour b * (e00 * y) = c • (e00 * y) := by
    intro y; rw [← mul_assoc, he, smul_mul_assoc]
  simp only [mul_sub, mul_assoc, he, hR, mul_smul_comm, smul_mul_assoc]
  abel

/-! ## §4  Assembly — every obligation at once -/

theorem ringCommutator_majoranaLH_offDiag_gammaF : ringCommutator majoranaLH_offDiag gammaF = 0 := by
  have h : gammaF * majoranaLH_offDiag = majoranaLH_offDiag * gammaF :=
    sub_eq_zero.mp ringCommutator_gammaF_majoranaLH_offDiag
  rw [ringCommutator, ← h, sub_self]

/-- ★★★ **THE RESULT.** The doubled operator `mk4 0 B B 0`, with `B = e00 · x · e00`:

* is **order-one on the `A ⊕ A°` double** (`IsOrderOneOpp`), with genuinely *off-diagonal* support;
* is **odd** for the doubled grading `diag(γ_F, −γ_F)`;
* is **nondegenerate**, `B ∘ B = B ≠ 0`;
* and `B` is **not a left multiplication** — for *any* `d`.

`[LB]` The last two clauses together are what `L yukawaBlockSym` could never supply. Its order-one
was free (`isOrderOne_of_leftMul`), so it certified nothing about the axiom; this one lives in a
condition that **admits no left or right multiplication at all**. -/
theorem offDiagonalDirac_all :
    IsOrderOneOpp piWeak piColour (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0)
    ∧ IsOddGen (mk4 0 majoranaLH_offDiag majoranaLH_offDiag 0)
    ∧ majoranaLH_offDiag * majoranaLH_offDiag ≠ 0
    ∧ ∀ d : HFBlock, majoranaLH_offDiag ≠ L (R := ℝ) d := by
  refine ⟨?_, ?_, majoranaLH_offDiag_sq_ne_zero, majoranaLH_offDiag_ne_leftMul⟩
  · rw [isOrderOneOpp_mk4_iff]
    refine ⟨fun a b => ?_, isTwistOne₁₂_majoranaLH_offDiag, isTwistOne₂₁_majoranaLH_offDiag, fun a b => ?_⟩ <;>
      simp [ringCommutator]
  · rw [isOddGen_offDiag_iff]
    exact ⟨ringCommutator_gammaF_majoranaLH_offDiag, ringCommutator_majoranaLH_offDiag_gammaF⟩


/-! ## Deprecated names (renamed 2026-10-03)

The witness is the forbidden `ν_L ↔ ν̄_L` term, not a Yukawa (`FiniteDim_Model_Construction` §2e). The old names stay as aliases so nothing downstream breaks. -/

@[deprecated majoranaLH_offDiag (since := "2026-10-03")] alias yukawaOffDiag := majoranaLH_offDiag
@[deprecated majoranaLH_offDiag_apply (since := "2026-10-03")] alias yukawaOffDiag_apply := majoranaLH_offDiag_apply
@[deprecated majoranaLH_offDiag_ne_leftMul (since := "2026-10-03")] alias yukawaOffDiag_ne_leftMul := majoranaLH_offDiag_ne_leftMul
@[deprecated majoranaLH_offDiag_ne_zero (since := "2026-10-03")] alias yukawaOffDiag_ne_zero := majoranaLH_offDiag_ne_zero
@[deprecated majoranaLH_offDiag_sq (since := "2026-10-03")] alias yukawaOffDiag_sq := majoranaLH_offDiag_sq
@[deprecated majoranaLH_offDiag_sq_ne_zero (since := "2026-10-03")] alias yukawaOffDiag_sq_ne_zero := majoranaLH_offDiag_sq_ne_zero
@[deprecated isTwistOne₁₂_majoranaLH_offDiag (since := "2026-10-03")] alias isTwistOne₁₂_yukawaOffDiag := isTwistOne₁₂_majoranaLH_offDiag
@[deprecated isTwistOne₂₁_majoranaLH_offDiag (since := "2026-10-03")] alias isTwistOne₂₁_yukawaOffDiag := isTwistOne₂₁_majoranaLH_offDiag
@[deprecated ringCommutator_gammaF_majoranaLH_offDiag (since := "2026-10-03")] alias ringCommutator_gammaF_yukawaOffDiag := ringCommutator_gammaF_majoranaLH_offDiag
@[deprecated ringCommutator_majoranaLH_offDiag_gammaF (since := "2026-10-03")] alias ringCommutator_yukawaOffDiag_gammaF := ringCommutator_majoranaLH_offDiag_gammaF

end Compatibility.NCG
