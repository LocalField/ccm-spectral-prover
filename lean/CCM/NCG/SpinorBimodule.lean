import CCM.NCG.Basic
import CCM.NCG.OrderZeroLinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# NCG/SpinorBimodule — the explicit `H_F` bimodule, and the retirement of `h_bimod`

This is the file `Spinor.lean` §4 names as the next target ("`DiracOperator.lean` or
`SpinorBimodule.lean` should construct the explicit 64D bimodule structure and prove `h_bimod`").
It does that, and in doing so establishes that **`h_bimod` was never an open mathematical
contract** — it is the residue of a mis-stated real-structure axiom.

## The two corrections this file makes

**1. `J_compatible` states the wrong axiom (load-bearing).**

`Spinor.lean` defines

    J_compatible ρ J J⁻¹  :=  ∀ b, J ∘ₗ ρ b ∘ₗ J⁻¹ = ρ (star b)

whose right-hand side is the **left** action of `star b`. Connes' real-structure axiom says that
`b ↦ J b* J⁻¹` is a representation of the **opposite** algebra — a *right* action. Forcing the
conjugated operator to be a left action collapses the order-zero axiom into commutativity of
`ρ(AFinite)`, which `Spinor.lean` §4 then correctly computes to be FALSE for the `ℍ` and `M₃(ℂ)`
factors. That false residue is exactly what got logged as the open contract `h_bimod`.

`regular_rep_order_zero` in the same file already uses the *correct* form
(`hJ_reg : ∀ b x, (J ∘ₗ ρ b ∘ₗ J⁻¹) x = x * star b`, i.e. right multiplication) and consequently
needs no contract at all. This file adopts that form generally: see `JRealStructure` below.

**2. The "64D vs 96D gap" is a units mismatch, not a missing 32 dimensions.**

Verified against Chamseddine–van Suijlekom, *A survey of spectral models of gravity coupled to
matter* (arXiv:1904.12392): the irreducible finite geometry has `H_F = ℂ^32` (p18); three
generations are obtained by *tripling* (p19); `D_F` is `32 × 32` for one generation and `96 × 96`
for three (p44); there are 16 fermions per generation (p45).

So `Fin 64 → ℝ` is **not** a truncation. 64 real = 32 complex = **one generation, at full size**.
The 96 in the literature is the *complex* dimension of *three* generations (192 real). The two
numbers were never on the same scale. See `finrank_real_HFGen` / `finrank_complex_HFThree` below,
which pin all four numbers as theorems.

## What remains genuinely open

The specific unital embeddings `AFinite → M₄(ℂ)` (which factor acts on the weak index, which on the
colour index) are **not** fixed here. They are content — but they are content for the **order-one**
condition and for `D_F`, not for order-zero: `bimod_order_zero` below holds for *every* pair of
embeddings. This is the Lean-side confirmation of the strand's recorded reading that order-0 is
generic and order-1 is the selector.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The carrier

`H_F` for one generation, as an honest bimodule rather than a bare `Fin 64 → ℝ`.

The index `Fin 4` carries the two physical 4-valued labels of the finite geometry: on one side the
weak/chirality index `(↑_L, ↓_L, ↑_R, ↓_R)`, on the other the lepton-plus-three-colours index
`(ℓ, r, g, b)`. A generation is `M₄(ℂ)` (the 16 fermions) together with a second copy for the 16
anti-fermions.
-/

/-- One 16-dimensional block of the finite Hilbert space: `ℂ`-dimension 16, `ℝ`-dimension 32.
Left multiplication acts on the row (weak) index, right multiplication on the column (colour)
index. -/
abbrev HFBlock : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- One generation: fermions ⊕ anti-fermions. `ℂ`-dimension 32, `ℝ`-dimension 64 — this is exactly
the `H_F = ℂ^32` of the irreducible finite geometry, and exactly the size of the existing
`HF = Fin 64 → ℝ` carrier in `NCG/Basic.lean`. -/
abbrev HFGen : Type := HFBlock × HFBlock

/-- Three generations, obtained by tripling. `ℂ`-dimension 96, `ℝ`-dimension 192. The algebra acts
trivially on the generation index; generation structure enters only through `D_F` (Yukawa/CKM). -/
abbrev HFThree : Type := Fin 3 → HFGen

/-! ## §2  The dimension count, as theorems

These four are what retire the `64D ↔ 96D` line in `Spinor.lean` §7. -/

/-- `ℂ`-dimension of one block is 16 (the 16 fermions of a generation). -/
theorem finrank_complex_HFBlock : Module.finrank ℂ HFBlock = 16 := by
  simp [HFBlock, Module.finrank_matrix]

/-- `ℝ`-dimension of one block is 32. -/
theorem finrank_real_HFBlock : Module.finrank ℝ HFBlock = 32 := by
  simp [HFBlock, Module.finrank_matrix, Complex.finrank_real_complex]

/-- **One generation has `ℂ`-dimension 32** — this is `H_F = ℂ^32` of the irreducible geometry. -/
theorem finrank_complex_HFGen : Module.finrank ℂ HFGen = 32 := by
  simp [HFGen, Module.finrank_prod, finrank_complex_HFBlock]

/-- **One generation has `ℝ`-dimension 64** — so `NCG/Basic.lean`'s `HF = Fin 64 → ℝ` is correctly
sized for one generation, and is not a truncation. -/
theorem finrank_real_HFGen : Module.finrank ℝ HFGen = 64 := by
  simp [HFGen, Module.finrank_prod, finrank_real_HFBlock]

/-- **Three generations have `ℂ`-dimension 96** — the `96 × 96` Dirac operator of the literature.
This is the number that was being compared against 64; it is a *complex* dimension for *three*
generations, against a *real* dimension for *one*. -/
theorem finrank_complex_HFThree : Module.finrank ℂ HFThree = 96 := by
  simp [HFThree, Module.finrank_pi_fintype, finrank_complex_HFBlock]

/-- Three generations have `ℝ`-dimension 192. -/
theorem finrank_real_HFThree : Module.finrank ℝ HFThree = 192 := by
  simp [HFThree, Module.finrank_pi_fintype, finrank_real_HFBlock]

/-! ## §3  The bimodule actions

Left action through a unital embedding `π : AFinite →ₐ[ℝ] M₄(ℂ)`; right action — the one realised
by `J (·)* J⁻¹` — through a possibly different embedding `π'`. Neither embedding is pinned here.
-/

variable (π π' : AFinite →ₐ[ℝ] HFBlock)

/-- Left action of `AFinite` on a block, through `π`. -/
noncomputable def bimodL (a : AFinite) : HFBlock →ₗ[ℝ] HFBlock := L (R := ℝ) (π a)

/-- Right action of `AFinite` on a block, through `π'`. This is the operator that the real
structure realises as `J ρ(b)* J⁻¹` — a representation of the *opposite* algebra. -/
noncomputable def bimodR (b : AFinite) : HFBlock →ₗ[ℝ] HFBlock := R_op (R := ℝ) (π' b)

/-- **Order zero on the explicit `H_F` bimodule — no open contract.**

For *any* pair of embeddings `π`, `π'`, the left and right actions commute. The proof is
`order_zero_general`, i.e. `mul_assoc`: `(π a * x) * π' b = π a * (x * π' b)`.

This is what `h_bimod` was trying to say. Stated on a carrier that actually has a bimodule
structure, it is free. -/
theorem bimod_order_zero (a b : AFinite) :
    bimodL π a ∘ₗ bimodR π' b = bimodR π' b ∘ₗ bimodL π a :=
  order_zero_general (R := ℝ) (π a) (π' b)

/-! ## §4  The correctly-stated real structure

The replacement for `Spinor.lean`'s `J_compatible`. The difference is the whole content: the
right-hand side is `R_op` (right multiplication), not `L` (left multiplication).
-/

/-- `J`-compatibility, **opposite-algebra form**: conjugation by `J` turns the representation into
a *right* action. This is Connes' axiom; `Spinor.lean`'s `J_compatible` mistakenly lands it in the
left action, which is what made `h_bimod` look unprovable. -/
def JRealStructure (J J_inv : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ b : AFinite, J ∘ₗ bimodL π b ∘ₗ J_inv = bimodR π' (star b)

/-- **The order-zero axiom, discharged.** Given the correctly-stated real structure, the Connes
order-zero condition `[ρ(a), J ρ(b) J⁻¹] = 0` holds for all `a b : AFinite`, with **no** side
contract. Compare `Spinor.lean`'s `spinor_order_zero`, which additionally assumes `h_bimod`. -/
theorem order_zero_of_JRealStructure
    (J J_inv : HFBlock →ₗ[ℝ] HFBlock)
    (hJ : JRealStructure π π' J J_inv)
    (a b : AFinite) :
    bimodL π a ∘ₗ (J ∘ₗ bimodL π b ∘ₗ J_inv) = (J ∘ₗ bimodL π b ∘ₗ J_inv) ∘ₗ bimodL π a := by
  rw [hJ b]
  exact bimod_order_zero π π' a (star b)

/-! ## §5  Status ledger (supersedes `Spinor.lean` §7 for the bimodule rows)

| Claim                                | Status | Was                                  |
|--------------------------------------|--------|--------------------------------------|
| `bimod_order_zero`                   | PROVED | `h_bimod`, logged OPEN CONTRACT      |
| `order_zero_of_JRealStructure`       | PROVED | `spinor_order_zero` + open contract  |
| `finrank_real_HFGen = 64`            | PROVED | "≈96D vs 64D discrepancy", logged GAP|
| `finrank_complex_HFThree = 96`       | PROVED | same row                             |
| explicit `π`, `π'` (weak/colour)     | PROVED | N-S3, `NCG/WeakColour.lean` (2026-07-31) |
| `D_F` and the order-one condition    | OPEN   | the actual selector                  |
| discrete LWE ↔ `H_F` reduction map   | OPEN   | unchanged                            |

The two rows that moved were not moved by new mathematics. They were moved by fixing an axiom and
by putting the real and complex dimension counts on the same scale.
-/

end Compatibility.NCG
