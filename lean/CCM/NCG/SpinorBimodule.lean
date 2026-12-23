import CCM.NCG.Basic
import CCM.NCG.OrderZeroLinear
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# The explicit `H_F` bimodule, and order zero

**The real structure.** Connes' axiom says that `b ↦ J b* J⁻¹` is a representation of the **opposite** algebra, a
*right* action. `JRealStructure` states it in that form, and `order_zero_of_JRealStructure` derives order zero from it
with no further hypothesis. `J_compatible` in `Spinor.lean` has the left action of `star b` instead, and there order
zero for all `a, b` amounts to commutativity of `ρ(AFinite)`.

**The dimension.** In Chamseddine–van Suijlekom, *A survey of spectral models of gravity coupled to
matter* (arXiv:1904.12392), the irreducible finite geometry has `H_F = ℂ^32` (p18); three
generations are obtained by *tripling* (p19); `D_F` is `32 × 32` for one generation and `96 × 96`
for three (p44); there are 16 fermions per generation (p45). So `Fin 64 → ℝ` is one generation at full size
(64 real = 32 complex), and 96 is the *complex* dimension of *three* generations (192 real). See `finrank_real_HFGen`
and `finrank_complex_HFThree`.

**The embeddings.** The unital embeddings `AFinite → M₄(ℂ)` (which factor acts on the weak index, which on the colour
index) are not fixed here, because `bimod_order_zero` holds for *every* pair. They matter for order **one**; see
`WeakColour.lean` and `OrderOne.lean`.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The carrier

`H_F` for one generation, as a bimodule rather than a bare `Fin 64 → ℝ`.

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

/-! ## §2  The dimension count -/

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

/-- **Three generations have `ℂ`-dimension 96** — the `96 × 96` Dirac operator of the literature. -/
theorem finrank_complex_HFThree : Module.finrank ℂ HFThree = 96 := by
  simp [HFThree, Module.finrank_pi_fintype, finrank_complex_HFBlock]

/-- Three generations have `ℝ`-dimension 192. -/
theorem finrank_real_HFThree : Module.finrank ℝ HFThree = 192 := by
  simp [HFThree, Module.finrank_pi_fintype, finrank_real_HFBlock]

/-! ## §3  The bimodule actions

Left action through a unital embedding `π : AFinite →ₐ[ℝ] M₄(ℂ)`; right action — the one realised
by `J (·)* J⁻¹` — through a possibly different embedding `π'`. Neither embedding is fixed here.
-/

variable (π π' : AFinite →ₐ[ℝ] HFBlock)

/-- Left action of `AFinite` on a block, through `π`. -/
noncomputable def bimodL (a : AFinite) : HFBlock →ₗ[ℝ] HFBlock := L (R := ℝ) (π a)

/-- Right action of `AFinite` on a block, through `π'`. This is the operator that the real
structure realises as `J ρ(b)* J⁻¹` — a representation of the *opposite* algebra. -/
noncomputable def bimodR (b : AFinite) : HFBlock →ₗ[ℝ] HFBlock := R_op (R := ℝ) (π' b)

/-- **Order zero on the explicit `H_F` bimodule.**

For *any* pair of embeddings `π`, `π'`, the left and right actions commute. The proof is
`order_zero_general`, i.e. `mul_assoc`: `(π a * x) * π' b = π a * (x * π' b)`. -/
theorem bimod_order_zero (a b : AFinite) :
    bimodL π a ∘ₗ bimodR π' b = bimodR π' b ∘ₗ bimodL π a :=
  order_zero_general (R := ℝ) (π a) (π' b)

/-! ## §4  The real structure

The right-hand side is `R_op` (right multiplication), not `L` (left multiplication) as in `J_compatible`
(`Spinor.lean`).
-/

/-- `J`-compatibility, **opposite-algebra form**: conjugation by `J` turns the representation into
a *right* action. This is Connes' axiom. -/
def JRealStructure (J J_inv : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ b : AFinite, J ∘ₗ bimodL π b ∘ₗ J_inv = bimodR π' (star b)

/-- **The order-zero axiom.** Given `JRealStructure`, the
order-zero condition `[ρ(a), J ρ(b) J⁻¹] = 0` holds for all `a b : AFinite`. -/
theorem order_zero_of_JRealStructure
    (J J_inv : HFBlock →ₗ[ℝ] HFBlock)
    (hJ : JRealStructure π π' J J_inv)
    (a b : AFinite) :
    bimodL π a ∘ₗ (J ∘ₗ bimodL π b ∘ₗ J_inv) = (J ∘ₗ bimodL π b ∘ₗ J_inv) ∘ₗ bimodL π a := by
  rw [hJ b]
  exact bimod_order_zero π π' a (star b)

/-! ## §5  Where the rest is

The embeddings `piWeak`, `piColour` are in `WeakColour.lean`, order one in `OrderOne.lean`, and the Dirac operator in
`CCMDirac.lean`. -/

end Compatibility.NCG
