import CCM.NCG.RealStructure

/-! # Doubling — the carrier `M₄(ℂ) × M₄(ℂ)` and order one on it

On the single block `M₄(ℂ)`, `JRealStructure piWeak piColour` has no solution for any `J` (`RealStructure.lean` §8): the
two embeddings have *different kernels* (`piWeak_colour_blind`, `piColour_weak_blind`), and `J` relates isomorphic
things. So the real structure lives on the doubled carrier, with a single faithful `π` and `π′` *derived* from `J`.

`IsOrderOne` is defined on `HFBlock →ₗ[ℝ] HFBlock`. Order one on the doubled carrier is a different predicate,
`IsOrderOneGen`, and `isOrderOneGen_blockDiag_iff` relates the two.

**There are two doublings in this file.** §2's actions are the *diagonal* ones (the same action on both summands), and
`IsOrderOneGen` is about that carrier. The Connes–Chamseddine doubling `H_F = A ⊕ A°` puts the **opposite** action on
the second summand, and is `IsOrderOneOpp` in §8. Both are instances of `IsOrderOneGenOf` (§7). On the diagonal double
every twist degenerates to a commutator and all four blocks obey one condition; on the Connes–Chamseddine double they
obey *four different* predicates.
-/

namespace Compatibility.NCG

open Matrix

variable (π π' : AFinite →ₐ[ℝ] HFBlock)

/-! ## §1  Componentwise algebra

Everything below is phrased through `prodEnd` rather than bare `LinearMap.prodMap`. That is
not cosmetic: `HFGen →ₗ[ℝ] HFGen` and the unfolded `HFBlock × HFBlock →ₗ[ℝ] HFBlock × HFBlock`
are defeq but carry *syntactically different* `Ring` instance terms, and `rw` matches up to
reducible unification on instances — so the two forms fail to match despite printing identically.
`prodEnd` pins the carrier once and every lemma below then composes. -/

/-- A pair of block endomorphisms as one endomorphism of the doubled carrier. -/
noncomputable def prodEnd (f g : HFBlock →ₗ[ℝ] HFBlock) : HFGen →ₗ[ℝ] HFGen := f.prodMap g

@[simp] theorem prodEnd_apply (f g : HFBlock →ₗ[ℝ] HFBlock) (x : HFGen) :
    prodEnd f g x = (f x.1, g x.2) := rfl

/-- A product endomorphism vanishes iff both legs do. -/
theorem prodEnd_eq_zero_iff (f g : HFBlock →ₗ[ℝ] HFBlock) :
    prodEnd f g = 0 ↔ f = 0 ∧ g = 0 := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (x, 0)).1) h
      simpa using this
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, x)).2) h
      simpa using this
  · rintro ⟨rfl, rfl⟩
    exact LinearMap.ext fun x => by simp

/-- The ring commutator of two product endomorphisms is the product endomorphism of the
commutators — this is the whole reason the transport works, and it is componentwise arithmetic. -/
theorem ringCommutator_prodEnd (f g f' g' : HFBlock →ₗ[ℝ] HFBlock) :
    ringCommutator (prodEnd f g) (prodEnd f' g')
      = prodEnd (ringCommutator f f') (ringCommutator g g') := by
  refine LinearMap.ext fun x => ?_
  simp [ringCommutator]

/-! ## §2  The doubled carrier's actions — diagonal (see the header) -/

/-- Left action of `AFinite` on `HFGen`, the same on both summands. -/
noncomputable def bimodLGen (a : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (bimodL π a) (bimodL π a)

/-- Right action of `AFinite` on `HFGen`, the same on both summands. -/
noncomputable def bimodRGen (b : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (bimodR π' b) (bimodR π' b)

/-- A block-diagonal operator on the doubled carrier. -/
noncomputable def blockDiag (D₁ D₂ : HFBlock →ₗ[ℝ] HFBlock) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd D₁ D₂

/-- **Order-one on the doubled carrier.** A different predicate from `IsOrderOne`, and named so. -/
def IsOrderOneGen (D : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∀ a b : AFinite,
    ringCommutator (ringCommutator D (bimodLGen π a)) (bimodRGen π' b) = 0

/-! ## §3  The transport lemma -/

/-- **The transport lemma.** Order-one on the doubled carrier, for a block-diagonal operator, is exactly
order-one on each block. So the `M₄(ℂ)` order-one results are the block statements of the doubled
one. -/
theorem isOrderOneGen_blockDiag_iff (D₁ D₂ : HFBlock →ₗ[ℝ] HFBlock) :
    IsOrderOneGen π π' (blockDiag D₁ D₂) ↔ IsOrderOne π π' D₁ ∧ IsOrderOne π π' D₂ := by
  have key : ∀ a b : AFinite,
      ringCommutator (ringCommutator (blockDiag D₁ D₂) (bimodLGen π a)) (bimodRGen π' b)
        = prodEnd (ringCommutator (ringCommutator D₁ (bimodL π a)) (bimodR π' b))
            (ringCommutator (ringCommutator D₂ (bimodL π a)) (bimodR π' b)) := by
    intro a b
    rw [blockDiag, bimodLGen, bimodRGen, ringCommutator_prodEnd, ringCommutator_prodEnd]
  constructor
  · intro h
    constructor
    · intro a b
      exact ((prodEnd_eq_zero_iff _ _).mp (by rw [← key a b]; exact h a b)).1
    · intro a b
      exact ((prodEnd_eq_zero_iff _ _).mp (by rw [← key a b]; exact h a b)).2
  · rintro ⟨h₁, h₂⟩ a b
    rw [key a b, prodEnd_eq_zero_iff]
    exact ⟨h₁ a b, h₂ a b⟩

/-- The diagonal special case, which is what a "same operator on both summands" `D` means. -/
theorem isOrderOneGen_blockDiag_self_iff (D : HFBlock →ₗ[ℝ] HFBlock) :
    IsOrderOneGen π π' (blockDiag D D) ↔ IsOrderOne π π' D := by
  rw [isOrderOneGen_blockDiag_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- **Non-vacuity travels with it.** The `M₄(ℂ)` failure witness transports too: if `D` is not
order-one on a block then `blockDiag D D` is not order-one on the double. -/
theorem not_isOrderOneGen_of_not_isOrderOne (D : HFBlock →ₗ[ℝ] HFBlock)
    (h : ¬ IsOrderOne π π' D) : ¬ IsOrderOneGen π π' (blockDiag D D) := by
  rw [isOrderOneGen_blockDiag_self_iff]
  exact h

/-! ## §4  Vacuity witnesses — the doubled predicate is non-vacuous *both ways*

`IsOrderOneGen` holds for some operators and fails for others, by transporting the witnesses for
`IsOrderOne`. -/

/-- **Inhabited.** A doubled left multiplication is order-one on the doubled carrier — the transport
of `isOrderOne_of_leftMul`. -/
theorem isOrderOneGen_of_leftMul (d : HFBlock) :
    IsOrderOneGen π π' (blockDiag (LinearMap.mulLeftRight ℝ (d, (1 : HFBlock)))
      (LinearMap.mulLeftRight ℝ (d, (1 : HFBlock)))) := by
  rw [isOrderOneGen_blockDiag_self_iff]
  exact isOrderOne_of_leftMul π π' d

/-- **Failable.** Some pair and some doubled `D` are *not* order-one on the doubled carrier — the
transport of `not_isOrderOne_witness`. With `isOrderOneGen_of_leftMul` this pins `IsOrderOneGen`
strictly between "always" and "never". -/
theorem not_isOrderOneGen_witness :
    ∃ (p p' : AFinite →ₐ[ℝ] HFBlock) (D : HFGen →ₗ[ℝ] HFGen), ¬ IsOrderOneGen p p' D := by
  obtain ⟨p, p', D, hD⟩ := not_isOrderOne_witness
  exact ⟨p, p', blockDiag D D, not_isOrderOneGen_of_not_isOrderOne p p' D hD⟩

/-! ## §5  The real structure on the diagonal double

`J` is the **summand swap**, hence off-diagonal, so `blockDiag` does not cover it and it is treated
directly here. §7a covers off-diagonal blocks on the diagonal double (`isOrderOneGen_iff_blocks`, for
*arbitrary* `T`), and §8 covers the Connes–Chamseddine double, where the off-diagonal conditions are
twists rather than commutators.

`RealStructure` §8 shows that no `J` works for `(piWeak, piColour)`. Here one exists: the doubled
carrier's two summands are *isomorphic by construction*. -/

/-- The **summand swap**, conjugate-transposed on each leg: the doubled carrier's `J`. Off-diagonal
by construction — this is the operator `blockDiag` cannot express. -/
noncomputable def swapJ : HFGen →ₗ[ℝ] HFGen where
  toFun p := ((p.2)ᴴ, (p.1)ᴴ)
  map_add' x y := by simp [Prod.ext_iff]
  map_smul' r x := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem swapJ_apply (p : HFGen) : swapJ p = ((p.2)ᴴ, (p.1)ᴴ) := rfl

/-- **`swapJ` is an involution**, so `ε = +1`, and `J_inv` may be taken to be `J` itself. For every
witness of `JRealStructureGen`, `J ∘ₗ J_inv = 1` follows (`comp_inv_eq_id_of_JRealStructureGen`,
`JCoherence.lean`). -/
theorem swapJ_comp_swapJ : swapJ ∘ₗ swapJ = LinearMap.id (R := ℝ) (M := HFGen) := by
  refine LinearMap.ext fun x => ?_
  simp

/-- The derived right representation: `π′ = (·)ᴴ ∘ π ∘ star`. It is *derived from `J`*, not supplied
alongside it. Two anti-homomorphisms compose to a
homomorphism, which is why this is an `AlgHom` at all. -/
noncomputable def piOp (π : AFinite →ₐ[ℝ] HFBlock) : AFinite →ₐ[ℝ] HFBlock where
  toFun a := (π (star a))ᴴ
  map_one' := by simp
  map_mul' a b := by simp [StarMul.star_mul, map_mul, Matrix.conjTranspose_mul]
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by
    -- The quaternion leg cannot go through `star_smul`: Mathlib has no `StarModule ℝ (Quaternion ℝ)`
    -- instance here, although it has `Quaternion.star_smul` and `Quaternion.star_coe`.
    -- So the three summands
    -- are proved separately,
    -- one `simp` each.
    have hs : star (algebraMap ℝ AFinite r) = algebraMap ℝ AFinite r := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [Prod.star_def, Algebra.algebraMap_eq_smul_one, star_smul]
      · simp [Prod.star_def, Quaternion.star_coe]
      · simp [Prod.star_def, Algebra.algebraMap_eq_smul_one, star_smul]
    show (π (star (algebraMap ℝ AFinite r)))ᴴ = algebraMap ℝ HFBlock r
    rw [hs, π.commutes]
    simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem piOp_apply (π : AFinite →ₐ[ℝ] HFBlock) (a : AFinite) :
    piOp π a = (π (star a))ᴴ := rfl

/-- **Faithfulness transports.** `π′` is injective exactly when `π` is, because it is `π` composed
with two bijections. -/
theorem piOp_injective_iff (π : AFinite →ₐ[ℝ] HFBlock) :
    Function.Injective (piOp π) ↔ Function.Injective π := by
  constructor
  · intro h a b hab
    have : piOp π (star a) = piOp π (star b) := by simp [hab]
    simpa using h this
  · intro h a b hab
    have : π (star a) = π (star b) := by
      have := congrArg Matrix.conjTranspose hab
      simpa using this
    simpa using h this

/-- **Order-one on the doubled carrier, phrased for the doubled actions.** -/
def JRealStructureGen (J J_inv : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∀ b : AFinite, J ∘ₗ bimodLGen π b ∘ₗ J_inv = bimodRGen π' (star b)

/-- Conjugating a left multiplication by conjugate-transpose gives a right multiplication — the
one-block core of the swap computation. -/
theorem conjTranspose_mulLeft (m x : HFBlock) : ((LinearMap.mulLeft ℝ m) xᴴ)ᴴ = x * mᴴ := by
  show (m * xᴴ)ᴴ = x * mᴴ
  simp [Matrix.conjTranspose_mul]

/-- **`JRealStructureGen` holds on the diagonal double**, by the
summand swap, for *every* faithful `π`, with `J_inv = J`. Conjugating the left action by the swap
produces the right action through the derived `π′`:

    J ∘ L_{π b} ∘ J⁻¹ (x,y) = (x · π(b)ᴴ, y · π(b)ᴴ) = R_{π′(star b)} (x,y).

The obstruction `not_JRealStructure_piWeak_piColour` is therefore specific to that pair. -/
theorem jRealStructureGen_swapJ (π : AFinite →ₐ[ℝ] HFBlock) :
    JRealStructureGen π (piOp π) swapJ swapJ := by
  intro b
  refine LinearMap.ext fun x => ?_
  show ((bimodL π b (x.1)ᴴ)ᴴ, (bimodL π b (x.2)ᴴ)ᴴ) = _
  simp [bimodL, bimodRGen, prodEnd, bimodR, L, R_op]
  exact ⟨conjTranspose_mulLeft _ _, conjTranspose_mulLeft _ _⟩

/-- `(π′ a)ᴴ = π (star a)`.

**Scope.** The real structure above belongs to the *diagonal double*: the two summands carry the same
action, so the swap is an intertwiner. The Connes–Chamseddine real structure lives on `A ⊕ A°`, with the
opposite action on the second summand.

It holds for **every** `π`, with no hypothesis, so it does not select an embedding. The conditions that do
are order one and an off-diagonal `D`.

A real structure `JRealStructure` forces equal ranks (`finrank_range_eq_of_JRealStructure`,
`JCoherence.lean`), and `range piWeak`, `range piColour` have real dimensions 6 and 20
(`NCG/RangeDimension.lean`). -/
theorem piOp_range_conjTranspose (π : AFinite →ₐ[ℝ] HFBlock) (a : AFinite) :
    (piOp π a)ᴴ = π (star a) := by
  simp

/-! ## §6  The four-block algebra

`blockDiag` names only the diagonal; the particle–antiparticle coupling lives in the off-diagonal
blocks. This section supplies the general operator on the doubled carrier, given by its four blocks. -/

/-- An arbitrary operator on the doubled carrier, given by its four blocks. -/
noncomputable def mk4 (A B C D : HFBlock →ₗ[ℝ] HFBlock) : HFGen →ₗ[ℝ] HFGen :=
  LinearMap.prod (A ∘ₗ LinearMap.fst ℝ HFBlock HFBlock + B ∘ₗ LinearMap.snd ℝ HFBlock HFBlock)
    (C ∘ₗ LinearMap.fst ℝ HFBlock HFBlock + D ∘ₗ LinearMap.snd ℝ HFBlock HFBlock)

@[simp] theorem mk4_apply (A B C D : HFBlock →ₗ[ℝ] HFBlock) (p : HFGen) :
    mk4 A B C D p = (A p.1 + B p.2, C p.1 + D p.2) := rfl

/-- `blockDiag` is the `B = C = 0` case — so everything proved about `mk4` specialises to it. -/
theorem blockDiag_eq_mk4 (D₁ D₂ : HFBlock →ₗ[ℝ] HFBlock) :
    blockDiag D₁ D₂ = mk4 D₁ 0 0 D₂ := by
  refine LinearMap.ext fun x => ?_
  simp [blockDiag, prodEnd]

/-- **`mk4` is fully general**: every operator on the doubled carrier is its own four blocks. So a
characterisation stated for `mk4` is a characterisation for arbitrary `D`, not for a family. -/
theorem mk4_blocks (T : HFGen →ₗ[ℝ] HFGen) :
    mk4 ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
        ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock))
        ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
        ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock)) = T := by
  refine LinearMap.ext fun p => ?_
  have hp : p = (p.1, 0) + (0, p.2) := by simp
  rw [mk4_apply]
  conv_rhs => rw [hp]
  rw [map_add]
  simp [Prod.ext_iff]

/-- A four-block operator vanishes iff all four blocks do. -/
theorem mk4_eq_zero_iff (A B C D : HFBlock →ₗ[ℝ] HFBlock) :
    mk4 A B C D = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_,
      LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (x, 0)).1) h; simpa using this
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, x)).1) h; simpa using this
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (x, 0)).2) h; simpa using this
    · have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (0, x)).2) h; simpa using this
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact LinearMap.ext fun x => by simp

/-- The **twisted commutator** `B g - f B`. This is *not* a commutator and must not be called
one — when the two summands carry **different** actions, an off-diagonal block sees `g` on the right
and `f` on the left, and there is no single operator it commutes with. It measures failure to
**intertwine** `f` with `g`, which degenerates to a commutator exactly when `f = g`. So it
has its own name. -/
noncomputable def twistCommutator (f g B : HFBlock →ₗ[ℝ] HFBlock) : HFBlock →ₗ[ℝ] HFBlock :=
  B * g - f * B

/-- On equal actions the twist **is** the commutator — the bridge between §7 and §8. -/
theorem twistCommutator_self (f B : HFBlock →ₗ[ℝ] HFBlock) :
    twistCommutator f f B = ringCommutator B f := rfl

/-- **The block calculus.** Bracketing a four-block operator against a product action acts
blockwise: commutators on the diagonal, **twists** off it. This one identity drives both §7 and §8,
and it is where the difference between them becomes visible. -/
theorem ringCommutator_mk4_prodEnd (A B C D f g : HFBlock →ₗ[ℝ] HFBlock) :
    ringCommutator (mk4 A B C D) (prodEnd f g)
      = mk4 (ringCommutator A f) (twistCommutator f g B)
            (twistCommutator g f C) (ringCommutator D g) := by
  refine LinearMap.ext fun p => ?_
  simp [ringCommutator, twistCommutator, prodEnd, Prod.ext_iff]
  constructor <;> abel

/-! ## §7  Order-one for **arbitrary independent actions**, and for **arbitrary `D`**

The two summands carry
*independent* actions (so the `A ⊕ A°` doubling is in scope, not just the diagonal one), and `D` is
an arbitrary four-block operator (so off-diagonal coupling is in scope, not just `blockDiag`). -/

/-- Order-one on the doubled carrier with independent left/right actions on each summand. -/
def IsOrderOneGenOf (LL LR RL RR : AFinite → (HFBlock →ₗ[ℝ] HFBlock))
    (D : HFGen →ₗ[ℝ] HFGen) : Prop :=
  ∀ a b : AFinite,
    ringCommutator (ringCommutator D (prodEnd (LL a) (LR a))) (prodEnd (RL b) (RR b)) = 0

/-- **The general transport lemma.** Order-one on the doubled carrier decomposes into four independent
block conditions: **commutator** conditions on the diagonal — each with respect to *its own*
summand's action — and **twist** conditions off it.

This subsumes `isOrderOneGen_blockDiag_iff`. With
`mk4_blocks`, it is a statement about *every* operator on the doubled carrier. -/
theorem isOrderOneGenOf_mk4_iff (LL LR RL RR : AFinite → (HFBlock →ₗ[ℝ] HFBlock))
    (A B C D : HFBlock →ₗ[ℝ] HFBlock) :
    IsOrderOneGenOf LL LR RL RR (mk4 A B C D) ↔
      (∀ a b, ringCommutator (ringCommutator A (LL a)) (RL b) = 0) ∧
      (∀ a b, twistCommutator (RL b) (RR b) (twistCommutator (LL a) (LR a) B) = 0) ∧
      (∀ a b, twistCommutator (RR b) (RL b) (twistCommutator (LR a) (LL a) C) = 0) ∧
      (∀ a b, ringCommutator (ringCommutator D (LR a)) (RR b) = 0) := by
  have key : ∀ a b : AFinite,
      ringCommutator (ringCommutator (mk4 A B C D) (prodEnd (LL a) (LR a)))
          (prodEnd (RL b) (RR b))
        = mk4 (ringCommutator (ringCommutator A (LL a)) (RL b))
              (twistCommutator (RL b) (RR b) (twistCommutator (LL a) (LR a) B))
              (twistCommutator (RR b) (RL b) (twistCommutator (LR a) (LL a) C))
              (ringCommutator (ringCommutator D (LR a)) (RR b)) := by
    intro a b
    rw [ringCommutator_mk4_prodEnd, ringCommutator_mk4_prodEnd]
  constructor
  · intro h
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩ <;>
      · have hab := h a b
        rw [key a b, mk4_eq_zero_iff] at hab
        first
          | exact hab.1 | exact hab.2.1 | exact hab.2.2.1 | exact hab.2.2.2
  · rintro ⟨h1, h2, h3, h4⟩ a b
    rw [key a b, mk4_eq_zero_iff]
    exact ⟨h1 a b, h2 a b, h3 a b, h4 a b⟩

/-! ### §7a  The diagonal double, off-diagonal blocks included -/

/-- `IsOrderOneGen` is the equal-actions instance of `IsOrderOneGenOf`. -/
theorem isOrderOneGen_eq_of :
    IsOrderOneGen π π' = IsOrderOneGenOf (bimodL π) (bimodL π) (bimodR π') (bimodR π') := rfl

/-- **All four blocks on the diagonal double.** For *every* operator on the doubled
carrier — off-diagonal blocks included — order-one is exactly order-one on each of the four blocks.

When both summands carry the same action, every twist degenerates to a commutator
(`twistCommutator_self`) and the off-diagonal blocks obey the same condition as the diagonal ones.
On the `A ⊕ A°` double (§8) the twists do not degenerate. -/
theorem isOrderOneGen_mk4_iff (A B C D : HFBlock →ₗ[ℝ] HFBlock) :
    IsOrderOneGen π π' (mk4 A B C D) ↔
      IsOrderOne π π' A ∧ IsOrderOne π π' B ∧ IsOrderOne π π' C ∧ IsOrderOne π π' D := by
  rw [isOrderOneGen_eq_of, isOrderOneGenOf_mk4_iff]
  rfl

/-- The same statement for an **arbitrary** `T`, via `mk4_blocks`: nothing is special about
operators presented in block form. -/
theorem isOrderOneGen_iff_blocks (T : HFGen →ₗ[ℝ] HFGen) :
    IsOrderOneGen π π' T ↔
      IsOrderOne π π' ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
      ∧ IsOrderOne π π' ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock))
      ∧ IsOrderOne π π' ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
      ∧ IsOrderOne π π' ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock))
      := by
  conv_lhs => rw [← mk4_blocks T]
  rw [isOrderOneGen_mk4_iff]

/-! ## §8  The Connes–Chamseddine doubling `H_F = A ⊕ A°`

The diagonal double of §2 put the **same** action on both summands. The CC doubling puts the
**opposite** action on the second: that is what `A°` means. It is
another instance of `isOrderOneGenOf_mk4_iff`. -/

/-- Left action of `A ⊕ A°`: left multiplication on `A`, **right** multiplication on `A°`. -/
noncomputable def bimodLOpp (a : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (bimodL π a) (R_op (R := ℝ) (π a))

/-- Right action of `A ⊕ A°`, mirror-image. -/
noncomputable def bimodROpp (b : AFinite) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (bimodR π' b) (L (R := ℝ) (π' b))

/-- Order-one on the `A ⊕ A°` double. -/
def IsOrderOneOpp (D : HFGen →ₗ[ℝ] HFGen) : Prop :=
  IsOrderOneGenOf (bimodL π) (fun a => R_op (R := ℝ) (π a))
    (bimodR π') (fun b => L (R := ℝ) (π' b)) D

/-- Order-one on the **second** summand, where the actions are reversed. A different predicate
from `IsOrderOne`. -/
def IsOrderOneOp (D : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : AFinite,
    ringCommutator (ringCommutator D (R_op (R := ℝ) (π a))) (L (R := ℝ) (π' b)) = 0

/-- The `(1,2)` off-diagonal condition on the `A ⊕ A°` double: a **twist**, not a commutator. -/
def IsTwistOne₁₂ (B : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : AFinite,
    twistCommutator (bimodR π' b) (L (R := ℝ) (π' b))
      (twistCommutator (bimodL π a) (R_op (R := ℝ) (π a)) B) = 0

/-- The `(2,1)` off-diagonal condition, the mirror twist. -/
def IsTwistOne₂₁ (C : HFBlock →ₗ[ℝ] HFBlock) : Prop :=
  ∀ a b : AFinite,
    twistCommutator (L (R := ℝ) (π' b)) (bimodR π' b)
      (twistCommutator (R_op (R := ℝ) (π a)) (bimodL π a) C) = 0

/-- **The transport lemma for `A ⊕ A°`.** Order-one on the CC double splits into
four conditions, and **they are four different predicates**:

* `(1,1)` — `IsOrderOne`, the original `M₄(ℂ)` condition, unchanged;
* `(2,2)` — `IsOrderOneOp`, order-one with **both actions reversed**;
* `(1,2)`, `(2,1)` — **twists**, which are not commutator conditions at all.

On the diagonal double
every twist degenerates to a commutator (`twistCommutator_self`) and all four blocks obey the *same*
condition — §7a. Here the two summands carry different actions, the degeneration does not happen,
and the off-diagonal blocks measure failure to **intertwine** the left action with the right one.
The particle–antiparticle coupling lives in exactly those blocks. -/
theorem isOrderOneOpp_mk4_iff (A B C D : HFBlock →ₗ[ℝ] HFBlock) :
    IsOrderOneOpp π π' (mk4 A B C D) ↔
      IsOrderOne π π' A ∧ IsTwistOne₁₂ π π' B ∧ IsTwistOne₂₁ π π' C ∧ IsOrderOneOp π π' D := by
  show IsOrderOneGenOf _ _ _ _ _ ↔ _
  rw [isOrderOneGenOf_mk4_iff]
  rfl

/-- The same, for an **arbitrary** operator on the CC double. -/
theorem isOrderOneOpp_iff_blocks (T : HFGen →ₗ[ℝ] HFGen) :
    IsOrderOneOpp π π' T ↔
      IsOrderOne π π' ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
      ∧ IsTwistOne₁₂ π π'
          ((LinearMap.fst ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock))
      ∧ IsTwistOne₂₁ π π'
          ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inl ℝ HFBlock HFBlock))
      ∧ IsOrderOneOp π π'
          ((LinearMap.snd ℝ HFBlock HFBlock) ∘ₗ T ∘ₗ (LinearMap.inr ℝ HFBlock HFBlock)) := by
  conv_lhs => rw [← mk4_blocks T]
  rw [isOrderOneOpp_mk4_iff]

/-- **`IsOrderOneOp` is inhabited** — a left multiplication satisfies it, because its inner
bracket against a *right* multiplication already vanishes by order-zero (`mul_assoc`). The mirror of
`isOrderOne_of_rightMul`. -/
theorem isOrderOneOp_of_leftMul (d : HFBlock) : IsOrderOneOp π π' (L (R := ℝ) d) := by
  intro a b
  have h : ringCommutator (L (R := ℝ) d) (R_op (R := ℝ) (π a)) = 0 := by
    refine LinearMap.ext fun x => ?_
    simp [ringCommutator, L, R_op, mul_assoc]
  rw [h]
  simp [ringCommutator]

/-! ## §9  On the CC double the twists are not commutators

`twistCommutator_self` says that the twist collapses to an ordinary commutator when `f = g`. On the CC
double `f = L_{π a}` and `g = R_{π a}`, so **`f = g` iff `π a` is central**. A non-central witness
therefore shows that the off-diagonal conditions are *different predicates* from the commutator ones.

This does **not** say that they constrain anything: that is a question about the dimension of the
solution space, not settled here. -/

/-- Left and right multiplication by `d` agree exactly when `d` is central. -/
theorem L_eq_R_op_iff (d : HFBlock) :
    L (R := ℝ) d = R_op (R := ℝ) d ↔ ∀ x : HFBlock, d * x = x * d := by
  constructor
  · intro h x
    have hx := congrArg (fun T : HFBlock →ₗ[ℝ] HFBlock => T x) h
    simpa [L, R_op] using hx
  · intro h
    refine LinearMap.ext fun x => ?_
    simpa [L, R_op] using h x

/-- Testing the twist at the **identity** separates the two predicates: `twist f g 1 = g - f`,
while `ringCommutator 1 f = 0` always. So they differ as soon as `f ≠ g`. -/
theorem twistCommutator_one (f g : HFBlock →ₗ[ℝ] HFBlock) :
    twistCommutator f g 1 = g - f := by
  rw [twistCommutator, one_mul, mul_one]

/-- The twist is **not** the commutator condition, whenever the two actions differ. -/
theorem twistCommutator_ne_ringCommutator_of_ne (f g : HFBlock →ₗ[ℝ] HFBlock) (h : f ≠ g) :
    twistCommutator f g 1 ≠ ringCommutator 1 f := by
  rw [twistCommutator_one, ringCommutator, one_mul, mul_one, sub_self]
  exact sub_ne_zero_of_ne (Ne.symm h)

/-! ### The concrete witness -/

/-- `π_weak(1,0,0) = diag(0,0,1,1)` — a nontrivial projection, visibly not a scalar. -/
noncomputable def ccWitness : AFinite := (1, 0, 0)

theorem piWeak_ccWitness : piWeak ccWitness = weakMat 1 0 := by
  show weakMat (1 : ℂ) (quatM2 0) = weakMat 1 0
  rw [map_zero]

/-- The witness is genuinely non-central: it kills the `(0,2)` entry from the left and
preserves it from the right. -/
theorem piWeak_ccWitness_noncentral :
    ¬ (∀ x : HFBlock, piWeak ccWitness * x = x * piWeak ccWitness) := by
  intro h
  have hx := h (Matrix.single (0 : Fin 4) (2 : Fin 4) (1 : ℂ))
  rw [piWeak_ccWitness] at hx
  have h02 := congrFun (congrFun hx 0) 2
  simp [weakMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply] at h02

theorem L_ne_R_op_piWeak_ccWitness :
    L (R := ℝ) (piWeak ccWitness) ≠ R_op (R := ℝ) (piWeak ccWitness) := by
  rw [Ne, L_eq_R_op_iff]
  exact piWeak_ccWitness_noncentral

/-- **The twist is not the commutator on the `A ⊕ A°` double.** The two summands carry different
actions, so the off-diagonal blocks obey a condition that is not the commutator condition — at
the identity they already disagree. -/
theorem ccDouble_twist_ne_commutator :
    twistCommutator (bimodL piWeak ccWitness) (R_op (R := ℝ) (piWeak ccWitness)) 1
      ≠ ringCommutator 1 (bimodL piWeak ccWitness) := by
  refine twistCommutator_ne_ringCommutator_of_ne _ _ ?_
  rw [bimodL]
  exact L_ne_R_op_piWeak_ccWitness

/-- The same fact in another form: the diagonal-double collapse
(`twistCommutator_self`) does **not** apply to the CC double at this `a`. -/
theorem ccDouble_actions_differ :
    bimodL piWeak ccWitness ≠ R_op (R := ℝ) (piWeak ccWitness) := by
  rw [bimodL]
  exact L_ne_R_op_piWeak_ccWitness

end Compatibility.NCG
