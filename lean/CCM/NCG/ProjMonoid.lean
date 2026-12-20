import CCM.NCG.PeelRank
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Data.Matrix.Block

/-! # The projection monoid `V(A)` and `K₀(A)` for a star ring (stage P)

Stage P of `Formalization/References/k0_AF_generators_design.md` (agent-workspace; Brody's go 12-19).

**Definitions, after Rørdam–Larsen–Laustsen** (*An Introduction to K-Theory for C\*-Algebras*, Ch. 2–3,
chapter level): projections over `A` at finite levels; `p ~₀ q` through a rectangular `v` with `p = v* v`,
`q = v v*`; `D(A)` with `⊕`; `K₀(A)` its Grothendieck group.
* `Proj A`: a projection `p ∈ M_ι(A)` at a finite level `ι`. **Deviation from the design sketch:** the level is
  an arbitrary finite type, not `Fin k`, so `⊕` is `fromBlocks` over `ι₁ ⊕ ι₂` with no `finSumFinEquiv`
  reindexing. The objects are the same up to the canonical reindex; the change removes the plumbing the
  design named as the main friction.
* `Proj.Rel` (rectangular MvN), an equivalence (`refl`, `symm`, `trans`); `VMon A := Quotient`.
* `Proj.sum` (`fromBlocks P 0 0 Q`), `Proj.Rel.sum` (well defined); `Proj.Rel.of_eq_submatrix` (reindexing
  along an equivalence keeps the class), which gives associativity, the zero laws and commutativity.
* `AddCommMonoid (VMon A)`; `K0 A := Algebra.GrothendieckAddGroup (VMon A)` (at the pin).
* `Proj.ofElem` (level one) and `ofElem_rel_iff`: at level one the relation is `KOClasses.MvN`.

Standard axioms or fewer, no `sorry`. Cancellativity of `VMon` is not proved in general; stage A proves
`V(A_F) ≃+ ℕ³`.
-/

open Matrix

namespace Compatibility.NCG.KOPairing

universe u

/-- A projection over `A`, at a finite level `ι`. -/
structure Proj (A : Type u) [Ring A] [StarRing A] where
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  p : Matrix ι ι A
  isProj : IsStarProjection p

attribute [instance] Proj.fι Proj.dι

variable {A : Type u} [Ring A] [StarRing A]

theorem Proj.conjT (P : Proj A) : P.pᴴ = P.p := P.isProj.isSelfAdjoint
theorem Proj.idem (P : Proj A) : P.p * P.p = P.p := P.isProj.isIdempotentElem.eq

/-- Rectangular Murray–von Neumann equivalence: `P = vᴴ v`, `Q = v vᴴ` (Rørdam–Larsen–Laustsen's `~₀`). -/
def Proj.Rel (P Q : Proj A) : Prop := ∃ v : Matrix Q.ι P.ι A, vᴴ * v = P.p ∧ v * vᴴ = Q.p

theorem Proj.Rel.refl (P : Proj A) : P.Rel P := ⟨P.p, by rw [P.conjT, P.idem], by rw [P.conjT, P.idem]⟩

theorem Proj.Rel.symm {P Q : Proj A} (h : P.Rel Q) : Q.Rel P := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨vᴴ, by rw [conjTranspose_conjTranspose]; exact h2, by rw [conjTranspose_conjTranspose]; exact h1⟩

theorem Proj.Rel.trans {P Q R : Proj A} (h1 : P.Rel Q) (h2 : Q.Rel R) : P.Rel R := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨w, hw1, hw2⟩ := h2
  refine ⟨w * v, ?_, ?_⟩
  · calc (w * v)ᴴ * (w * v) = vᴴ * (wᴴ * w) * v := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = vᴴ * (v * vᴴ) * v := by rw [hw1, hv2]
      _ = (vᴴ * v) * (vᴴ * v) := by simp only [Matrix.mul_assoc]
      _ = P.p := by rw [hv1, P.idem]
  · calc (w * v) * (w * v)ᴴ = w * (v * vᴴ) * wᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = w * (wᴴ * w) * wᴴ := by rw [hv2, hw1]
      _ = (w * wᴴ) * (w * wᴴ) := by simp only [Matrix.mul_assoc]
      _ = R.p := by rw [hw2, R.idem]

instance Proj.setoid (A : Type u) [Ring A] [StarRing A] : Setoid (Proj A) where
  r := Proj.Rel
  iseqv := ⟨Proj.Rel.refl, Proj.Rel.symm, Proj.Rel.trans⟩

/-- The projection monoid `V(A)` (Rørdam–Larsen–Laustsen's `D(A)`). -/
abbrev VMon (A : Type u) [Ring A] [StarRing A] := Quotient (Proj.setoid A)

/-- Direct sum `P ⊕ Q`. -/
def Proj.sum (P Q : Proj A) : Proj A where
  ι := P.ι ⊕ Q.ι
  p := fromBlocks P.p 0 0 Q.p
  isProj := by
    refine ⟨?_, ?_⟩
    · show fromBlocks P.p 0 0 Q.p * fromBlocks P.p 0 0 Q.p = fromBlocks P.p 0 0 Q.p
      rw [fromBlocks_multiply]; simp [P.idem, Q.idem]
    · show star (fromBlocks P.p 0 0 Q.p) = fromBlocks P.p 0 0 Q.p
      rw [star_eq_conjTranspose, fromBlocks_conjTranspose]; simp [P.conjT, Q.conjT]

theorem Proj.Rel.sum {P P' Q Q' : Proj A} (h1 : P.Rel P') (h2 : Q.Rel Q') : (P.sum Q).Rel (P'.sum Q') := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨w, hw1, hw2⟩ := h2
  refine ⟨fromBlocks v 0 0 w, ?_, ?_⟩
  · change (fromBlocks v 0 0 w : Matrix (P'.ι ⊕ Q'.ι) (P.ι ⊕ Q.ι) A)ᴴ * fromBlocks v 0 0 w
      = fromBlocks P.p 0 0 Q.p
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hv1, hw1]
  · change (fromBlocks v 0 0 w : Matrix (P'.ι ⊕ Q'.ι) (P.ι ⊕ Q.ι) A) * (fromBlocks v 0 0 w)ᴴ
      = fromBlocks P'.p 0 0 Q'.p
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]; simp [hv2, hw2]

/-- Reindexing a projection along an equivalence does not change its class. -/
theorem Proj.Rel.of_eq_submatrix (P Q : Proj A) (e : Q.ι ≃ P.ι) (h : Q.p = P.p.submatrix e e) :
    P.Rel Q := by
  refine ⟨P.p.submatrix e id, ?_, ?_⟩
  · rw [conjTranspose_submatrix]
    have := submatrix_mul_equiv P.pᴴ P.p id e id
    rw [this, P.conjT, P.idem]; rfl
  · rw [conjTranspose_submatrix]
    have := submatrix_mul_equiv P.p P.pᴴ e (Equiv.refl P.ι) e
    simp only [Equiv.coe_refl] at this
    rw [this, P.conjT, P.idem, h]

/-- The zero projection (empty level). -/
def Proj.zero : Proj A where
  ι := Empty
  p := 0
  isProj := ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩

instance : Add (VMon A) := ⟨Quotient.map₂ Proj.sum fun _ _ h1 _ _ h2 => Proj.Rel.sum h1 h2⟩
instance : Zero (VMon A) := ⟨⟦Proj.zero⟧⟩

theorem VMon.mk_add (P Q : Proj A) : (⟦P⟧ : VMon A) + ⟦Q⟧ = ⟦P.sum Q⟧ := rfl

instance : AddCommMonoid (VMon A) where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun P Q R => ?_
    simp only [VMon.mk_add]
    refine Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.sumAssoc _ _ _).symm ?_)
    ext (x | x | x) (y | y | y) <;> rfl
  zero_add a := by
    refine Quotient.inductionOn a fun P => ?_
    refine Quotient.sound (Proj.Rel.symm
      (Proj.Rel.of_eq_submatrix P (Proj.zero.sum P) (Equiv.emptySum Empty P.ι) ?_))
    ext (x | x) (y | y)
    · exact x.elim
    · exact x.elim
    · exact y.elim
    · rfl
  add_zero a := by
    refine Quotient.inductionOn a fun P => ?_
    refine Quotient.sound (Proj.Rel.symm
      (Proj.Rel.of_eq_submatrix P (P.sum Proj.zero) (Equiv.sumEmpty P.ι Empty) ?_))
    ext (x | x) (y | y)
    · rfl
    · exact y.elim
    · exact x.elim
    · exact x.elim
  add_comm a b := by
    refine Quotient.inductionOn₂ a b fun P Q => ?_
    simp only [VMon.mk_add]
    refine Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.sumComm _ _) ?_)
    ext (x | x) (y | y) <;> rfl
  nsmul := nsmulRec

/-- `K₀(A)`: the Grothendieck group of `V(A)`. -/
abbrev K0 (A : Type u) [Ring A] [StarRing A] := Algebra.GrothendieckAddGroup (VMon A)

/-- A projection of `A` itself, at level one. -/
@[reducible] def Proj.ofElem (e : A) (he : IsStarProjection e) : Proj A where
  ι := Unit
  p := Matrix.of fun _ _ => e
  isProj := by
    refine ⟨?_, ?_⟩
    · show (Matrix.of fun _ _ => e) * (Matrix.of fun _ _ => e) = Matrix.of fun (_ : Unit) (_ : Unit) => e
      ext; simp [Matrix.mul_apply, he.isIdempotentElem.eq]
    · show star (Matrix.of fun _ _ => e) = Matrix.of fun (_ : Unit) (_ : Unit) => e
      ext; simp [Matrix.star_apply, he.isSelfAdjoint.star_eq]

/-- Level one is `KOClasses.MvN`. -/
theorem ofElem_rel_iff {e f : A} (he : IsStarProjection e) (hf : IsStarProjection f) :
    (Proj.ofElem e he).Rel (Proj.ofElem f hf) ↔ MvN e f := by
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨v () (), ?_, ?_⟩
    · have := congrFun (congrFun h1 ()) (); simpa [Matrix.mul_apply, Proj.ofElem] using this
    · have := congrFun (congrFun h2 ()) (); simpa [Matrix.mul_apply, Proj.ofElem] using this
  · rintro ⟨v, h1, h2⟩
    refine ⟨Matrix.of fun _ _ => v, ?_, ?_⟩
    · ext; simp [Matrix.mul_apply, Proj.ofElem, h1]
    · ext; simp [Matrix.mul_apply, Proj.ofElem, h2]

end Compatibility.NCG.KOPairing
