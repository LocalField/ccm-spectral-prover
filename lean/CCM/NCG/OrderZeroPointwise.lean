import CCM.NCG.Basic

open MulOpposite

/-!
# Order-zero, pointwise form (with the real structure `J`)

Moved 2026-07-25 from `Compatibility/OrderZero.lean` (root namespace). Theorem body unchanged;
the statement was **renamed** from `chamseddine_order_zero` to `orderZero_realStructure`.

## Why the rename

`OrderZero.lean` and `FullOrderZero.lean` both declared a theorem named `chamseddine_order_zero`,
and they are **not** two spellings of one fact:

| former home | statement | real structure |
|---|---|---|
| `OrderZero.lean` (here) | `L_act a ∘ J_act_J_inv b` with `J_act_J_inv b x = x * star b` | **yes** — conjugates by `J` |
| `FullOrderZero.lean` (`OrderZeroLinear.lean`) | `L a ∘ₗ R_op b` with `R_op b = mulRight b` | **no** — plain bimodule |

The old shared name read as redundancy, which invites deleting "the duplicate" — and deleting the
wrong one silently drops the `star`. The two names now say which is which. The Chamseddine
attribution lives here in prose rather than in an identifier, per the route note below: the
statement itself is `mul_assoc`-cheap and carries no Standard-Model-specific content.

## Route note (2026-07-20) — the genericism is intended, and permanent

This holds by associativity alone; see `order_zero_general` in `OrderZeroLinear.lean`. That is not
a defect awaiting a stronger proof: order-zero is a **well-formedness condition on the carrier**,
and it stays cheap at every stage of the build. What improves along the route is the *object* it is
asserted about — regular bimodule (here) → abstract `ρ` with `h_bimod` carried (`Spinor.lean`) →
an explicit `H_F` bimodule, where order-zero holds *by construction* because a bimodule is by
definition one whose left and right actions commute.

⚠ **CORRECTION 2026-07-30.** The final rung of this route note previously read "→ the real
**96-dimensional** `H_F`, where **`h_bimod` is discharged** by construction". Both clauses are
retired, and this file was the last place in the NCG cluster where the pre-correction picture
survived intact:

* **Not 96-dimensional.** `H_F = ℂ^32` for one generation (64 real); 96 is the *complex* dimension
  of *three* generations. Chamseddine–van Suijlekom arXiv:1904.12392 pp. 18/19/44. The counts are
  theorems in `NCG/SpinorBimodule.lean` §2.
* **`h_bimod` is retired, not discharged.** It was the residue of a mis-stated real-structure
  axiom (`Spinor.lean`'s `J_compatible` put `J b* J⁻¹` in the *left* action; Connes' axiom puts it
  in the opposite algebra). See `Spinor.lean` §3 ⚠ CORRECTION.

The *reasoning* of the rung was right and is kept: a bimodule's actions commute by definition. That
is now `SpinorBimodule.bimod_order_zero`, and it holds for **any** pair of embeddings
`AFinite →ₐ[ℝ] M₄(ℂ)` — which strengthens this file's genericism claim rather than weakening it.

Measure this strand by which carrier is in play, never by whether this proof got harder. Because it
is free, it doubles as a cheap regression oracle — a candidate `H_F` failing order-zero is not a
bimodule, detected without touching `D`. The real theorem is one rung up at order-**one**, which
constrains `D`. Ladder and Lean targets: `Formalization/Concept_Maps/Connes_SM_Map.md` §1a.
-/

namespace Compatibility.NCG

/-! ## Actions on the Hilbert space -/

/-- Left action of `a ∈ A` on the bimodule is left multiplication: `x ↦ a * x`. -/
def L_act {A : Type*} [Mul A] (a : A) : A → A := fun x => a * x

/-- The real structure `J` conjugates the left action into a right action of the adjoint:
`J b J⁻¹ x = x * b*`. -/
def J_act_J_inv {A : Type*} [Mul A] [Star A] (b : A) : A → A := fun x => x * (star b)

/-! ## Order-zero axiom

The left action of `a` and the `J`-conjugated action of `b` commute for all `a, b` in the finite
algebra: `[a, J b J⁻¹] = 0`.
-/

/-- **Order-zero on the regular bimodule, `J`-conjugated form.**
`[L_a, J b J⁻¹] = 0` on `AFinite`, by associativity. -/
theorem orderZero_realStructure (a b : AFinite) :
    L_act a ∘ J_act_J_inv b = J_act_J_inv b ∘ L_act a := by
  funext x
  simp only [L_act, J_act_J_inv, Function.comp_apply]
  exact (mul_assoc a x (star b)).symm

end Compatibility.NCG
