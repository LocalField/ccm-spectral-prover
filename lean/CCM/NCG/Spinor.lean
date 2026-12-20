import CCM.NCG.Basic
import Mathlib.Algebra.Algebra.Hom

open MulOpposite

/-!
# Spinor representation — the v36 formal bridge

Moved 2026-07-25 from `Compatibility/SpinorRepresentation.lean` (root namespace). **All theorem
bodies unchanged.** The only edits: the file now lives in `namespace Compatibility.NCG` and takes
`AFinite` / `HF` from `NCG/Basic.lean` instead of redeclaring them (it was the third of three
independent declarations of `AFinite`), and §5's prose now cites `orderZero_regular` under its
current name.

The missing link between the order-zero files (algebra acting on itself) and a concrete
representation `ρ : AFinite →ₐ[ℝ] End(HF)`.

Three theorems, with honest documentation of what each requires:

1. `rep_preserves_comm` — algebra hom transfers commutativity (requires `h_comm : a * b = b * a`).
2. `spinor_order_zero` — order-zero axiom on `HF` (requires `hJ` **and** `h_bimod`).
   `hJ` : `J` intertwines `ρ` with the star-opposite.
   `h_bimod` : the specific `HF` representation satisfies `[ρ(a), Jρ(b)J⁻¹] = 0`.
   ~~**`h_bimod` is the OPEN CONTRACT.**~~ **RETIRED 2026-07-30** — artifact of `J_compatible`,
   see the ⚠ CORRECTION in §3. Order-zero is proved unconditionally in `NCG/SpinorBimodule.lean`.
3. `j_compatible_bimod` — derives `h_bimod` from `hJ` + commutativity of `ρ`-images, for reference.

Key design decisions documented in §5. ~~Dimensional gap: `HF = Fin 64 → ℝ` (64D); the actual
Connes–Chamseddine `H_F` ≈ 96D.~~ **NO GAP — units mismatch, resolved 2026-07-30.** 64 real = 32
complex = **one generation at full size**; the 96 of the literature is a *complex* dimension for
*three* generations (192 real). Six `finrank` theorems in `NCG/SpinorBimodule.lean` §2.

⚠ This header line survived the 2026-07-30 sweep of §3/§4/§7 and was corrected 2026-07-31. **`[G]`
When retiring a claim, sweep the file's own summary header — it is the first thing read and the last
thing edited.**
-/

namespace Compatibility.NCG

/-! ## §2  Rep-preserves-commutativity

For ANY algebra hom `ρ : A →ₐ[R] End_R(M)`: if `a * b = b * a` in `A`, then
`ρ(a) ∘ ρ(b) = ρ(b) ∘ ρ(a)` in `End(M)`.

This is the cleanest transferable fact. It does NOT require `J`. The hypothesis `h_comm` is
explicit — it is NOT automatically true in `AFinite` (`M₃(ℂ)` is non-commutative).
-/

variable {R : Type*} [CommSemiring R]
variable {A : Type*} [Semiring A] [Algebra R A]
variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- If `a` and `b` commute in `A`, their images under any algebra hom
`ρ : A →ₐ[R] End_R(M)` commute as linear endomorphisms of `M`. -/
theorem rep_preserves_comm
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (a b : A)
    (h_comm : a * b = b * a) :
    ρ a ∘ₗ ρ b = ρ b ∘ₗ ρ a := by
  -- ρ a ∘ₗ ρ b is definitionally ρ a * ρ b in End_R(M).
  -- AlgHom.map_mul : ρ (a * b) = ρ a * ρ b  (where * = ∘ₗ by rfl).
  show ρ a * ρ b = ρ b * ρ a
  rw [← map_mul, ← map_mul, h_comm]

/-! ## §3  The order-zero axiom on `HF`

The Connes–Chamseddine spectral triple `(AFinite, H_F, D)` satisfies the order-zero axiom:

  `[ρ(a), J_HF ∘ ρ(b) ∘ J_HF⁻¹] = 0`    for all `a, b : AFinite`.

This theorem has TWO hypotheses that cannot be avoided:

**hJ** (J-compatibility): `J_HF` intertwines `ρ` with the star-opposite,
`J_HF ∘ ρ(b) ∘ J_HF⁻¹ = ρ(star b)`. This is a property of the specific `J`
(charge-conjugation operator).

**h_bimod** (bimodule order-zero): `ρ(a)` and `ρ(star b)` COMMUTE on `HF`. This is the CONTENT of
the order-zero axiom — it encodes that `H_F` is a left-right `AFinite`-bimodule where the two sides
do not interfere. It does NOT follow from algebra alone (it fails for the `ℍ` and `M₃(ℂ)` factors
considered as abstract algebras).

That `h_bimod` holds for the SPECIFIC Connes–Chamseddine `H_F` is a theorem about the
representation, not about `AFinite` itself. It is left as the OPEN CONTRACT.

⚠ **CORRECTION 2026-07-30 — `h_bimod` is RETIRED. It was an artifact, not mathematics.**

The defect is in `J_compatible` below: it states `J ∘ₗ ρ b ∘ₗ J⁻¹ = ρ (star b)`, whose RHS is the
**left** action of `star b`. Connes' real-structure axiom says `b ↦ J b* J⁻¹` represents the
**opposite** algebra — a *right* action. Forcing it to be a left action collapses order-zero into
commutativity of `ρ(AFinite)`, which §4 then correctly computes to be FALSE for `ℍ` and `M₃(ℂ)`.
That false residue is what got logged as an open contract.

Note `regular_rep_order_zero` (§5) already uses the CORRECT form — `hJ_reg : … x = x * star b`,
right multiplication — and correspondingly needs no contract. `NCG/SpinorBimodule.lean` adopts that
form generally as `JRealStructure`, and proves `bimod_order_zero` (order-zero for *every* pair of
embeddings `AFinite →ₐ[ℝ] M₄(ℂ)`, by `mul_assoc`) and `order_zero_of_JRealStructure` (the full
axiom, no side contract). Both are sorry-free and axiom-clean.

The theorems below are kept as-is and remain true as stated — `spinor_order_zero` is a correct
implication; it is its hypothesis that was unsatisfiable.
-/

/-- J-compatibility: `J_HF` intertwines `ρ` with the star-opposite action.
`J_HF ∘ ρ(b) ∘ J_HF_inv = ρ(star b)` for all `b`.
This must be discharged for the specific charge-conjugation `J`. -/
def J_compatible
    [Star A]
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (J_HF : M →ₗ[R] M)
    (J_HF_inv : M →ₗ[R] M) : Prop :=
  ∀ b : A, J_HF ∘ₗ ρ b ∘ₗ J_HF_inv = ρ (star b)

/-- **Order-zero axiom on `H_F`.**

Given `ρ : AFinite →ₐ[ℝ] End(H_F)`, `hJ` (J intertwines ρ with star-opposite), and
`h_bimod` (`ρ(a)` and `ρ(star b)` commute on `H_F`), the full order-zero axiom holds.

NOTE: ~~`h_bimod` is the open contract~~ — **RETIRED 2026-07-30 (see §3 ⚠ CORRECTION).** The
hypothesis is unsatisfiable as stated, so this theorem is a correct but vacuously-applicable
implication. Use `SpinorBimodule.order_zero_of_JRealStructure` instead, which carries no side
contract. The instruction below — "construct the bimodule structure and show left and right actions
commute" — was the right instruction, and that is exactly `SpinorBimodule.bimod_order_zero`. -/
theorem spinor_order_zero
    [Star AFinite] [StarRing AFinite]
    (ρ : AFinite →ₐ[ℝ] (HF →ₗ[ℝ] HF))
    (J_HF J_HF_inv : HF →ₗ[ℝ] HF)
    (hJ : J_compatible ρ J_HF J_HF_inv)
    (a b : AFinite)
    (h_bimod : ρ a ∘ₗ ρ (star b) = ρ (star b) ∘ₗ ρ a) :
    ρ a ∘ₗ (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) =
    (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) ∘ₗ ρ a := by
  -- Step 1: substitute J_HF ∘ ρ(b) ∘ J_HF_inv = ρ(star b) via hJ
  rw [hJ b]
  -- Step 2: the goal is now exactly h_bimod
  exact h_bimod

/-! ## §4  What `h_bimod` requires: bimodule vs algebra

The proof of `spinor_order_zero` reduces cleanly to `h_bimod`. What does `h_bimod` actually say,
and where does it come from? For `AFinite = ℂ × ℍ_ℝ × M₃(ℂ)`:

* `ℂ` factor: `a = α`, `b = β`. `star β = β*`. `α * β* = β* * α` (`ℂ` commutative).
  So `rep_preserves_comm` applies: no bimodule needed. ✓
* `ℍ_ℝ` factor: `a = q₁`, `b = q₂`. `star q₂ = q₂̄`. `q₁ * q₂̄ ≠ q₂̄ * q₁` in general.
  So `a * star b = star b * a` is FALSE in `ℍ`. ✗
* `M₃(ℂ)` factor: two generic matrices `A`, `B`. `A * B* ≠ B* * A`. ✗

This means `h_bimod` CANNOT be derived from `rep_preserves_comm` (§2). It is a property of the
SPECIFIC representation `ρ` on `H_F`.

For the true Connes–Chamseddine triple, `H_F` is a bimodule where the left action of `a` acts on
the first tensor factor and the right action of `b` on the second; left and right actions trivially
commute on different tensor factors. That is the mathematical content `h_bimod` needs to capture.

~~STATUS: OPEN CONTRACT.~~ **STATUS 2026-07-30: DONE, and the contract was ill-posed.** The named
target `SpinorBimodule.lean` exists. It constructs the explicit bimodule
(`HFBlock = M₄(ℂ)`, `HFGen = HFBlock × HFBlock` at 64 real = 32 complex = one generation) and
proves `bimod_order_zero` for **any** pair of embeddings — so the "mathematical content `h_bimod`
needs to capture", described correctly in the paragraph above, turns out to be `mul_assoc`. What
made it look hard was `J_compatible`, not the mathematics. See §3 ⚠ CORRECTION.
-/

/-! ## §5  Connection to `orderZero_regular` (from `OrderZeroLinear.lean`)

`orderZero_regular` proves `(L a) ∘ (R_op b) = (R_op b) ∘ (L a)` for all `a b : AFinite`, where `L`
acts by LEFT multiplication and `R_op` by RIGHT multiplication, both on `AFinite` AS A MODULE OVER
ITSELF. This is purely associativity: `a * (x * b) = (a * x) * b`. Always true.

Its connection to `spinor_order_zero` requires `ρ` to be the REGULAR REPRESENTATION
(`ρ(a)(x) = a * x`, `M = AFinite`) and `J` to satisfy `J_HF ∘ ρ(b) ∘ J_HF_inv = R_op(b)`. In that
case `h_bimod` follows directly. For an ARBITRARY (non-regular) representation `ρ` this shortcut is
unavailable, and `h_bimod` must be proved from the bimodule construction.
-/

/-- Specialisation of `spinor_order_zero` to the REGULAR representation (`AFinite` acting on
itself). Here `h_bimod` follows from `orderZero_regular` (`mul_assoc`), and no separate proof is
needed. This makes explicit both that order-zero IS sufficient for the regular bimodule, and why it
is not sufficient for arbitrary representations. -/
theorem regular_rep_order_zero
    [Star AFinite] [StarRing AFinite]
    (ρ_reg : AFinite →ₐ[ℝ] (AFinite →ₗ[ℝ] AFinite))
    -- ρ_reg is the left-multiplication representation: ρ_reg(a)(x) = a * x
    (h_reg : ∀ a x : AFinite, ρ_reg a x = a * x)
    -- J maps right multiplication to star: J ∘ ρ(b) ∘ J⁻¹ = R_op(star b)
    (J_reg J_reg_inv : AFinite →ₗ[ℝ] AFinite)
    (hJ_reg : ∀ b x : AFinite, (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) x = x * star b)
    (a b : AFinite) :
    ρ_reg a ∘ₗ (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) =
    (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) ∘ₗ ρ_reg a := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  -- Goal: (ρ_reg a)(J_reg ((ρ_reg b)(J_reg_inv x)))
  --     = J_reg ((ρ_reg b)(J_reg_inv ((ρ_reg a) x)))
  -- Use h_reg: (ρ_reg a) y = a * y
  -- Use hJ_reg (at x and at ρ_reg a x): unfolds J ∘ ρ_reg b ∘ J_reg_inv
  have step_l : (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) x = x * star b := hJ_reg b x
  have step_r : (J_reg ∘ₗ ρ_reg b ∘ₗ J_reg_inv) (ρ_reg a x) = (ρ_reg a x) * star b :=
    hJ_reg b (ρ_reg a x)
  -- Unfold the comp applications in the steps
  simp only [LinearMap.comp_apply] at step_l step_r
  -- Now step_l : J_reg ((ρ_reg b)(J_reg_inv x)) = x * star b
  -- And step_r : J_reg ((ρ_reg b)(J_reg_inv ((ρ_reg a) x))) = (ρ_reg a x) * star b
  rw [h_reg, step_l, step_r, h_reg, mul_assoc]

/-! ## §6  J-compatibility implies commutativity via `rep_preserves_comm`

If additionally `a * star b = star b * a` holds in `A` (true for commutative subalgebras, e.g. the
`ℂ` factor of `AFinite`), then `h_bimod` follows from J-compatibility + `rep_preserves_comm`.
-/

/-- When `a * star b = star b * a` (commuting elements), J-compatibility implies the full
order-zero axiom via `rep_preserves_comm`. Sufficient for the `ℂ` factor of `AFinite`. -/
theorem j_compatible_bimod
    [Star A] [StarRing A]
    (ρ : A →ₐ[R] (M →ₗ[R] M))
    (J_HF J_HF_inv : M →ₗ[R] M)
    (hJ : J_compatible ρ J_HF J_HF_inv)
    (a b : A)
    (h_comm : a * star b = star b * a) :
    ρ a ∘ₗ (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) =
    (J_HF ∘ₗ ρ b ∘ₗ J_HF_inv) ∘ₗ ρ a := by
  rw [hJ b]
  exact rep_preserves_comm ρ a (star b) h_comm

/-! ## §7  Formal trace summary

| Theorem                     | Status   | Requires                        |
|-----------------------------|----------|---------------------------------|
| `rep_preserves_comm`        | PROVED   | `h_comm : a*b = b*a` in `A`     |
| `spinor_order_zero`         | PROVED   | `hJ` + `h_bimod` — hypothesis **RETIRED**, see below |
| `regular_rep_order_zero`    | PROVED   | `mul_assoc` (always true)       |
| `j_compatible_bimod`        | PROVED   | `hJ` + `h_comm` (`ℂ` factor)    |
| `h_bimod` for `ℍ`, `M₃(ℂ)`  | RETIRED  | artifact of `J_compatible`; see ⚠ CORRECTION in §3 |
| `J_compatible` for specific `J` | SUPERSEDED | wrong axiom; use `SpinorBimodule.JRealStructure` |
| 64D `HF` ↔ real Connes `H_F`| RESOLVED | units mismatch; `SpinorBimodule` §2 proves 64ℝ=32ℂ=1 gen, 96ℂ=3 gen |
| `bimod_order_zero`          | PROVED   | `SpinorBimodule`; `mul_assoc`, any embeddings |
| `order_zero_of_JRealStructure` | PROVED | `SpinorBimodule`; no side contract |
| explicit `π, π' : AFinite →ₐ M₄(ℂ)` | OPEN | weak/colour assignment — order-**one** content |
| order-one condition         | PROVED   | `NCG/OrderOne.lean` 2026-07-31: `IsOrderOne` stated, free on one-sided `D`, and **failable** (`not_isOrderOne_witness`) |
| `D_F` itself                | OPEN     | self-adjointness, oddness w.r.t. `γ_F`, `J`-sign — N-S4 |
| discrete LWE ↔ cont. `HF`   | GAP      | `ℤ_q^n → ℝ^64` reduction map    |

~~The open contract `h_bimod : ρ a ∘ₗ ρ (star b) = ρ (star b) ∘ₗ ρ a` is NOT a trivial algebraic
fact. It is the formalization target …~~

⚠ **2026-07-30 — this tail directly contradicted the `RETIRED` row in the table above it, and is
now corrected.** `h_bimod` as written is not a trivial algebraic fact because it is the **wrong
statement**: it asks two *left* actions to commute. The Connes axiom asks a left action to commute
with a *right* one, which is `mul_assoc`. The question it was posing — "are `L_act` /
`J_act_J_inv` independently correct, or do they need a structural constraint enforcing bimodule
behaviour?" — has the answer: **they need the bimodule, and once they have it the constraint is
free.** That is `NCG/SpinorBimodule.lean`.
-/

end Compatibility.NCG
