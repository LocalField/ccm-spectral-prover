import CCM.NCG.K0AF
import CCM.NCG.PatiSalamCut

/-! # Projection monoids of the Mukhanov line's algebras: `C₊ = M₂(ℍ)`, `ACC`, `A_PS` (stage C₊)

Stage C₊ of `Formalization/References/k0_AF_generators_design.md` (agent-workspace; Brody's go 12-19). `ℍ` is
Hamilton's quaternions (fence `blackboard-H`). `C₊ = M₂(ℍ)` and `C₋ = M₄(ℂ)` are the slash-gamma Clifford algebras
of Chamseddine–Connes–Mukhanov (`SlashClifford.lean`); `ACC = M₂(ℍ) × M₄(ℂ)`, and `A_PS = ℍ × ℍ × M₄(ℂ)` after the
grading cut (`PatiSalamCut.lean`).

**Proved** `[LB]` (standard axioms or fewer):
* `flat`/`unflat` (`M_κι(M_n(D)) ≅ M_{(κ×n)(ι×n)}(D)`), compatible with products and `ᴴ`.
* ★ `rankVEquiv : VMon (M_n(D)) ≃+ ℕ` for `D ∈ {ℂ, ℍ}`, `n > 0`; so `V(C₊) ≃+ ℕ` and `V(C₋) ≃+ ℕ`.
* ★ `cplus_level1_classes`: a projection of `C₊` has real trace `0`, `1` or `2` (`reTr_le_card`, from
  `diag_le_one`); with `mvnRect_iff_reTr` these are its three level-one classes. `quat_witness` (`PeelRank`) is a
  class-`1` projection of `C₊` that is neither diagonal nor complex.
* ★ `prodVEquiv : VMon (A × B) ≃+ VMon A × VMon B` for star rings (`Proj.rel_iff_prod`; surjectivity by padding
  each factor with a zero block, `Proj.rel_sum_zeroAt`); ★ `rankDEquiv : VMon D ≃+ ℕ`.
* ★ `VACCEquiv : VMon ACC ≃+ ℕ × ℕ` and ★ `VAPSEquiv : VMon APS ≃+ ℕ × ℕ × ℕ`.

This closes the gap that the Mukhanov note's owed item 6 names (classifying the projections of `C₊` before the
Pati–Salam pairing can be read on classes). `[G]` **Not claimed:** the `A_PS` pairing and its finite Poincaré
duality (owed item 6 itself), `K₀` groups of these algebras (the Grothendieck step is as in `K0AF` and not
repeated here).
-/

open Matrix

namespace Compatibility.NCG.KOPairing

section Flatten

variable {D : Type*} [Ring D] [StarRing D] {n : ℕ}

/-- `M_κι(M_n(D)) → M_{(κ×n)(ι×n)}(D)`. -/
def flat {κ ι : Type} (p : Matrix κ ι (Matrix (Fin n) (Fin n) D)) : Matrix (κ × Fin n) (ι × Fin n) D :=
  fun a b => p a.1 b.1 a.2 b.2

/-- The inverse of `flat`. -/
def unflat {κ ι : Type} (w : Matrix (κ × Fin n) (ι × Fin n) D) : Matrix κ ι (Matrix (Fin n) (Fin n) D) :=
  fun a b s t => w (a, s) (b, t)

theorem flat_unflat {κ ι : Type} (w : Matrix (κ × Fin n) (ι × Fin n) D) : flat (unflat w) = w := rfl

theorem flat_mul {κ ι ν : Type} [Fintype ι] (p : Matrix κ ι (Matrix (Fin n) (Fin n) D))
    (q : Matrix ι ν (Matrix (Fin n) (Fin n) D)) : flat (p * q) = flat p * flat q := by
  ext a b; simp [flat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem flat_conjTranspose {κ ι : Type} (p : Matrix κ ι (Matrix (Fin n) (Fin n) D)) :
    flat pᴴ = (flat p)ᴴ := by
  ext a b; simp [flat, Matrix.conjTranspose_apply, Matrix.star_apply]

theorem flat_injective {κ ι : Type} {p q : Matrix κ ι (Matrix (Fin n) (Fin n) D)} (h : flat p = flat q) :
    p = q := by
  ext a b s t; exact congrFun (congrFun h (a, s)) (b, t)

end Flatten

section MatrixFactor

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [PeelEntries D] {n : ℕ}

theorem Proj.flat_isProj (P : Proj (Matrix (Fin n) (Fin n) D)) : IsStarProjection (flat P.p) :=
  ⟨by show flat P.p * flat P.p = flat P.p; rw [← flat_mul, P.idem],
   by show star (flat P.p) = flat P.p; rw [star_eq_conjTranspose, ← flat_conjTranspose, P.conjT]⟩

/-- The rank coordinate on projections over `M_n(D)`. -/
noncomputable def rkM (P : Proj (Matrix (Fin n) (Fin n) D)) : ℝ := reTr (flat P.p)

theorem rel_iff_rkM (P Q : Proj (Matrix (Fin n) (Fin n) D)) : P.Rel Q ↔ rkM P = rkM Q := by
  constructor
  · rintro ⟨v, h1, h2⟩
    simp only [rkM, ← h1, ← h2, flat_mul, flat_conjTranspose]; exact reTr_mul_comm _ _
  · intro h
    obtain ⟨w, h1, h2⟩ := (mvnRect_iff_reTr' P.flat_isProj Q.flat_isProj).mpr h
    refine ⟨unflat w, flat_injective ?_, flat_injective ?_⟩
    · rw [flat_mul, flat_conjTranspose, flat_unflat, h1]
    · rw [flat_mul, flat_conjTranspose, flat_unflat, h2]

theorem rkM_sum (P Q : Proj (Matrix (Fin n) (Fin n) D)) : rkM (P.sum Q) = rkM P + rkM Q := by
  have key : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a : Matrix ι₁ ι₁ (Matrix (Fin n) (Fin n) D))
      (d : Matrix ι₂ ι₂ (Matrix (Fin n) (Fin n) D)),
      reTr (flat (fromBlocks a 0 0 d)) = reTr (flat a) + reTr (flat d) := by
    intro ι₁ ι₂ _ _ a d
    simp [reTr, flat, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact key P.p Q.p

theorem rkM_zero : rkM (Proj.zero : Proj (Matrix (Fin n) (Fin n) D)) = 0 := by
  simp [rkM, reTr, Proj.zero]

theorem rkM_nat (P : Proj (Matrix (Fin n) (Fin n) D)) : ∃ k : ℕ, (k : ℝ) = rkM P :=
  reTr_nat P.flat_isProj

/-- The rank on `V(M_n(D))`. -/
noncomputable def rankV : VMon (Matrix (Fin n) (Fin n) D) →+ ℕ where
  toFun := Quotient.lift (fun P => ⌊rkM P⌋₊) fun P Q h => by simp [(rel_iff_rkM P Q).mp h]
  map_zero' := by show ⌊rkM (Proj.zero : Proj (Matrix (Fin n) (Fin n) D))⌋₊ = 0; simp [rkM_zero]
  map_add' a b := Quotient.inductionOn₂ a b fun P Q => by
    show ⌊rkM (P.sum Q)⌋₊ = ⌊rkM P⌋₊ + ⌊rkM Q⌋₊
    obtain ⟨k, hk⟩ := rkM_nat P
    obtain ⟨l, hl⟩ := rkM_nat Q
    rw [rkM_sum, ← hk, ← hl, ← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

theorem rankV_mk (P : Proj (Matrix (Fin n) (Fin n) D)) : ((rankV ⟦P⟧ : ℕ) : ℝ) = rkM P := by
  obtain ⟨k, hk⟩ := rkM_nat P
  show ((⌊rkM P⌋₊ : ℕ) : ℝ) = rkM P
  rw [← hk]; simp

theorem rankV_injective : Function.Injective (rankV : VMon (Matrix (Fin n) (Fin n) D) →+ ℕ) := by
  intro a b
  refine Quotient.inductionOn₂ a b fun P Q h => Quotient.sound ((rel_iff_rkM P Q).mpr ?_)
  rw [← rankV_mk, ← rankV_mk, h]

/-- The rank-one idempotent `E₀₀` of `M_n(D)`. -/
theorem e00_isProj (hn : 0 < n) :
    IsStarProjection (Matrix.single (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) (1 : D)) := by
  rw [isStarProjection_iff']
  refine ⟨by simp [Matrix.single_mul_single_same], ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem rankV_e00 (hn : 0 < n) :
    rankV (⟦Proj.ofElem _ (e00_isProj (D := D) hn)⟧ : VMon (Matrix (Fin n) (Fin n) D)) = 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [rankV_mk]
  simp only [rkM, reTr, flat, Proj.ofElem, Matrix.of_apply, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton, Matrix.single_apply]
  have re1 : PeelEntries.re (1 : D) = 1 := by
    rw [show (1 : D) = algebraMap ℝ D 1 from (map_one _).symm, PeelEntries.re_algebraMap]
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [re1]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- ★ `V(M_n(D)) ≃+ ℕ` for `D ∈ {ℂ, ℍ}` and `n > 0`: in particular `V(C₊) = V(M₂(ℍ)) ≃+ ℕ` and
`V(C₋) = V(M₄(ℂ)) ≃+ ℕ`. -/
noncomputable def rankVEquiv (hn : 0 < n) : VMon (Matrix (Fin n) (Fin n) D) ≃+ ℕ :=
  AddEquiv.ofBijective rankV ⟨rankV_injective, fun k =>
    ⟨k • ⟦Proj.ofElem _ (e00_isProj (D := D) hn)⟧, by rw [map_nsmul, rankV_e00, smul_eq_mul, mul_one]⟩⟩

theorem diag_le_one {m : Type} [Fintype m] [DecidableEq m] {p : Matrix m m D} (hp : IsStarProjection p)
    (i : m) : ∑ j, PeelEntries.re (star (p j i) * p j i) ≤ 1 := by
  set c := ∑ j, PeelEntries.re (star (p j i) * p j i) with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun j _ => re_star_mul_self_nonneg _
  have hge : PeelEntries.re (star (p i i) * p i i) ≤ c :=
    Finset.single_le_sum (f := fun j => PeelEntries.re (star (p j i) * p j i))
      (fun j _ => re_star_mul_self_nonneg _) (Finset.mem_univ i)
  rw [proj_diag hp i, ← hc, PeelEntries.star_algebraMap, ← map_mul, PeelEntries.re_algebraMap] at hge
  nlinarith

/-- `reTr p ≤ card` for a projection. -/
theorem reTr_le_card {m : Type} [Fintype m] [DecidableEq m] {p : Matrix m m D} (hp : IsStarProjection p) :
    reTr p ≤ Fintype.card m := by
  rw [reTr_proj hp]
  calc ∑ i, ∑ j, PeelEntries.re (star (p j i) * p j i) ≤ ∑ _i : m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => diag_le_one hp i
    _ = Fintype.card m := by simp

end MatrixFactor

/-- ★ **The level-one classes of `C₊ = M₂(ℍ)`** (Hamilton's quaternions): every projection has real trace
`0`, `1` or `2`, and two projections are MvN-equivalent iff their real traces agree (`mvnRect_iff_reTr`).
`quat_witness` is a class-`1` projection that is neither diagonal nor complex. -/
theorem cplus_level1_classes {c : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)} (hc : IsStarProjection c) :
    reTr c = 0 ∨ reTr c = 1 ∨ reTr c = 2 := by
  obtain ⟨k, hk⟩ := reTr_nat hc
  have hle : (k : ℝ) ≤ 2 := by rw [hk]; simpa using reTr_le_card hc
  have hk2 : k ≤ 2 := by exact_mod_cast hle
  interval_cases k <;> simp [← hk]

section Product

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

def fstM {κ ι : Type} (p : Matrix κ ι (A × B)) : Matrix κ ι A := fun a b => (p a b).1
def sndM {κ ι : Type} (p : Matrix κ ι (A × B)) : Matrix κ ι B := fun a b => (p a b).2

theorem fstM_mul {κ ι ν : Type} [Fintype ι] (p : Matrix κ ι (A × B)) (q : Matrix ι ν (A × B)) :
    fstM (p * q) = fstM p * fstM q := by ext a b; simp [fstM, Matrix.mul_apply, Prod.fst_sum]
theorem sndM_mul {κ ι ν : Type} [Fintype ι] (p : Matrix κ ι (A × B)) (q : Matrix ι ν (A × B)) :
    sndM (p * q) = sndM p * sndM q := by ext a b; simp [sndM, Matrix.mul_apply, Prod.snd_sum]
theorem fstM_conjTranspose {κ ι : Type} (p : Matrix κ ι (A × B)) : fstM pᴴ = (fstM p)ᴴ := by
  ext a b; simp [fstM, Matrix.conjTranspose_apply]
theorem sndM_conjTranspose {κ ι : Type} (p : Matrix κ ι (A × B)) : sndM pᴴ = (sndM p)ᴴ := by
  ext a b; simp [sndM, Matrix.conjTranspose_apply]
theorem prodM_ext {κ ι : Type} {p q : Matrix κ ι (A × B)} (h1 : fstM p = fstM q) (h2 : sndM p = sndM q) :
    p = q :=
  Matrix.ext fun a b => Prod.ext (congrFun (congrFun h1 a) b) (congrFun (congrFun h2 a) b)

def Proj.fst (P : Proj (A × B)) : Proj A where
  ι := P.ι
  p := fstM P.p
  isProj := ⟨by show fstM P.p * fstM P.p = fstM P.p; rw [← fstM_mul, P.idem],
    by show star (fstM P.p) = fstM P.p; rw [star_eq_conjTranspose, ← fstM_conjTranspose, P.conjT]⟩

def Proj.snd (P : Proj (A × B)) : Proj B where
  ι := P.ι
  p := sndM P.p
  isProj := ⟨by show sndM P.p * sndM P.p = sndM P.p; rw [← sndM_mul, P.idem],
    by show star (sndM P.p) = sndM P.p; rw [star_eq_conjTranspose, ← sndM_conjTranspose, P.conjT]⟩

theorem Proj.rel_iff_prod (P Q : Proj (A × B)) : P.Rel Q ↔ P.fst.Rel Q.fst ∧ P.snd.Rel Q.snd := by
  constructor
  · rintro ⟨v, h1, h2⟩
    refine ⟨⟨fstM v, ?_, ?_⟩, ⟨sndM v, ?_, ?_⟩⟩
    · show (fstM v)ᴴ * fstM v = fstM P.p; rw [← fstM_conjTranspose, ← fstM_mul, h1]
    · show fstM v * (fstM v)ᴴ = fstM Q.p; rw [← fstM_conjTranspose, ← fstM_mul, h2]
    · show (sndM v)ᴴ * sndM v = sndM P.p; rw [← sndM_conjTranspose, ← sndM_mul, h1]
    · show sndM v * (sndM v)ᴴ = sndM Q.p; rw [← sndM_conjTranspose, ← sndM_mul, h2]
  · rintro ⟨⟨v₁, a1, a2⟩, ⟨v₂, b1, b2⟩⟩
    let v : Matrix Q.ι P.ι (A × B) := fun a b => (v₁ a b, v₂ a b)
    refine ⟨v, prodM_ext ?_ ?_, prodM_ext ?_ ?_⟩
    · rw [fstM_mul, fstM_conjTranspose]; exact a1
    · rw [sndM_mul, sndM_conjTranspose]; exact b1
    · rw [fstM_mul, fstM_conjTranspose]; exact a2
    · rw [sndM_mul, sndM_conjTranspose]; exact b2

/-- The zero projection at level `κ`. -/
def Proj.zeroAt {R : Type*} [Ring R] [StarRing R] (κ : Type) [Fintype κ] [DecidableEq κ] : Proj R where
  ι := κ
  p := 0
  isProj := ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩

/-- `[p | 0]`: pad with zero columns. -/
def padCols {R : Type*} [Zero R] {ι κ : Type} (p : Matrix ι ι R) : Matrix ι (ι ⊕ κ) R :=
  Matrix.of fun a b => Sum.elim (fun b' => p a b') (fun _ => 0) b

theorem sum_zero_aux {R : Type*} [Ring R] [StarRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : Matrix ι ι R) (hp : pᴴ = p) (hpp : p * p = p) :
    (padCols (κ := κ) p)ᴴ * padCols (κ := κ) p = fromBlocks p 0 0 0 ∧
      padCols (κ := κ) p * (padCols (κ := κ) p)ᴴ = p := by
  have hs : ∀ a x, star (p a x) = p x a := fun a x => congrFun (congrFun hp x) a
  refine ⟨?_, ?_⟩
  · ext (x | x) (y | y)
    · have := congrFun (congrFun hpp x) y
      simp only [Matrix.mul_apply] at this
      simp [padCols, Matrix.mul_apply, Matrix.conjTranspose_apply, hs, this]
    all_goals simp [padCols, Matrix.mul_apply, Matrix.conjTranspose_apply]
  · ext a b
    have := congrFun (congrFun hpp a) b
    simp only [Matrix.mul_apply] at this
    simp [padCols, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply, hs, this]

theorem Proj.rel_sum_zeroAt {R : Type*} [Ring R] [StarRing R] (P : Proj R) (κ : Type) [Fintype κ]
    [DecidableEq κ] : (P.sum (Proj.zeroAt κ)).Rel P := by
  obtain ⟨h1, h2⟩ := sum_zero_aux (κ := κ) P.p P.conjT P.idem
  exact ⟨_, h1, h2⟩

theorem Proj.rel_zeroAt_sum {R : Type*} [Ring R] [StarRing R] (P : Proj R) (κ : Type) [Fintype κ]
    [DecidableEq κ] : ((Proj.zeroAt κ).sum P).Rel P :=
  (Proj.Rel.of_eq_submatrix _ _ (Equiv.sumComm _ _) (by ext (x | x) (y | y) <;> rfl)).symm.trans
    (Proj.rel_sum_zeroAt P κ)

/-- `V(A × B) → V(A) × V(B)`. -/
noncomputable def prodV : VMon (A × B) →+ VMon A × VMon B where
  toFun := Quotient.lift (fun P => ((⟦P.fst⟧ : VMon A), (⟦P.snd⟧ : VMon B))) fun P Q h =>
    Prod.ext (Quotient.sound ((Proj.rel_iff_prod P Q).mp h).1) (Quotient.sound ((Proj.rel_iff_prod P Q).mp h).2)
  map_zero' := Prod.ext (Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.refl _) (by ext x; exact x.elim)))
    (Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.refl _) (by ext x; exact x.elim)))
  map_add' a b := Quotient.inductionOn₂ a b fun P Q => Prod.ext
    (Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.refl _) (by ext (x | x) (y | y) <;> rfl)))
    (Quotient.sound (Proj.Rel.of_eq_submatrix _ _ (Equiv.refl _) (by ext (x | x) (y | y) <;> rfl)))

theorem prodV_injective : Function.Injective (prodV : VMon (A × B) →+ VMon A × VMon B) := by
  intro a b
  refine Quotient.inductionOn₂ a b fun P Q h => Quotient.sound ((Proj.rel_iff_prod P Q).mpr ⟨?_, ?_⟩)
  · exact Quotient.exact (congrArg Prod.fst h)
  · exact Quotient.exact (congrArg Prod.snd h)

theorem prodV_surjective : Function.Surjective (prodV : VMon (A × B) →+ VMon A × VMon B) := by
  rintro ⟨x, y⟩
  refine Quotient.inductionOn₂ x y fun X Y => ?_
  let W : Proj (A × B) :=
    { ι := X.ι ⊕ Y.ι
      p := fun a b => ((fromBlocks X.p 0 0 0 : Matrix (X.ι ⊕ Y.ι) (X.ι ⊕ Y.ι) A) a b,
        (fromBlocks 0 0 0 Y.p : Matrix (X.ι ⊕ Y.ι) (X.ι ⊕ Y.ι) B) a b)
      isProj := by
        refine ⟨prodM_ext ?_ ?_, prodM_ext ?_ ?_⟩
        · show fstM _ = fstM _; rw [fstM_mul]; show fromBlocks X.p 0 0 0 * fromBlocks X.p 0 0 0 = _
          rw [fromBlocks_multiply]; simp [X.idem]; rfl
        · show sndM _ = sndM _; rw [sndM_mul]; show fromBlocks 0 0 0 Y.p * fromBlocks 0 0 0 Y.p = _
          rw [fromBlocks_multiply]; simp [Y.idem]; rfl
        · show fstM (star _) = fstM _; rw [star_eq_conjTranspose, fstM_conjTranspose]
          show (fromBlocks X.p 0 0 0)ᴴ = _; rw [fromBlocks_conjTranspose]; simp [X.conjT]; rfl
        · show sndM (star _) = sndM _; rw [star_eq_conjTranspose, sndM_conjTranspose]
          show (fromBlocks 0 0 0 Y.p)ᴴ = _; rw [fromBlocks_conjTranspose]; simp [Y.conjT]; rfl }
  refine ⟨⟦W⟧, Prod.ext ?_ ?_⟩
  · exact Quotient.sound ((Proj.Rel.of_eq_submatrix (X.sum (Proj.zeroAt Y.ι)) W.fst (Equiv.refl _)
      (by ext (a | a) (b | b) <;> rfl)).symm.trans (Proj.rel_sum_zeroAt X Y.ι))
  · exact Quotient.sound ((Proj.Rel.of_eq_submatrix ((Proj.zeroAt X.ι).sum Y) W.snd (Equiv.refl _)
      (by ext (a | a) (b | b) <;> rfl)).symm.trans (Proj.rel_zeroAt_sum Y X.ι))

/-- ★ `V(A × B) ≃+ V(A) × V(B)` for star rings. -/
noncomputable def prodVEquiv : VMon (A × B) ≃+ VMon A × VMon B :=
  AddEquiv.ofBijective prodV ⟨prodV_injective, prodV_surjective⟩

end Product

section DivFactor

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [PeelEntries D]

theorem Proj.rel_iff_reTr (P Q : Proj D) : P.Rel Q ↔ reTr P.p = reTr Q.p :=
  mvnRect_iff_reTr' P.isProj Q.isProj

theorem reTr_fromBlocks {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] (a : Matrix ι₁ ι₁ D)
    (d : Matrix ι₂ ι₂ D) : reTr (fromBlocks a 0 0 d) = reTr a + reTr d := by
  simp [reTr, Fintype.sum_sum_type]

/-- The rank on `V(D)`, `D ∈ {ℂ, ℍ}`. -/
noncomputable def rankDV : VMon D →+ ℕ where
  toFun := Quotient.lift (fun P => ⌊reTr P.p⌋₊) fun P Q h => by simp [(Proj.rel_iff_reTr P Q).mp h]
  map_zero' := by show ⌊reTr (Proj.zero : Proj D).p⌋₊ = 0; simp [reTr, Proj.zero]
  map_add' a b := Quotient.inductionOn₂ a b fun P Q => by
    show ⌊reTr (P.sum Q).p⌋₊ = ⌊reTr P.p⌋₊ + ⌊reTr Q.p⌋₊
    have hs : reTr (P.sum Q).p = reTr P.p + reTr Q.p := reTr_fromBlocks P.p Q.p
    obtain ⟨k, hk⟩ := reTr_nat P.isProj
    obtain ⟨l, hl⟩ := reTr_nat Q.isProj
    rw [hs, ← hk, ← hl, ← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast]

theorem rankDV_mk (P : Proj D) : ((rankDV ⟦P⟧ : ℕ) : ℝ) = reTr P.p := by
  obtain ⟨k, hk⟩ := reTr_nat P.isProj
  show ((⌊reTr P.p⌋₊ : ℕ) : ℝ) = reTr P.p
  rw [← hk]; simp

theorem one_isProj : IsStarProjection (1 : D) := ⟨IsIdempotentElem.one, by simp [IsSelfAdjoint]⟩

/-- ★ `V(D) ≃+ ℕ` for `D ∈ {ℂ, ℍ}`. -/
noncomputable def rankDEquiv : VMon D ≃+ ℕ :=
  AddEquiv.ofBijective rankDV ⟨fun a b => Quotient.inductionOn₂ a b fun P Q h =>
      Quotient.sound ((Proj.rel_iff_reTr P Q).mpr (by rw [← rankDV_mk, ← rankDV_mk, h])),
    fun k => ⟨k • ⟦Proj.ofElem (1 : D) one_isProj⟧, by
      rw [map_nsmul]
      have h1 : rankDV (⟦Proj.ofElem (1 : D) one_isProj⟧ : VMon D) = 1 := by
        apply Nat.cast_injective (R := ℝ)
        rw [rankDV_mk]
        simp only [reTr, Proj.ofElem, Matrix.of_apply, Fintype.univ_unit, Finset.sum_singleton]
        rw [show (1 : D) = algebraMap ℝ D 1 from (map_one _).symm, PeelEntries.re_algebraMap]
        simp
      rw [h1, smul_eq_mul, mul_one]⟩⟩

end DivFactor

/-- ★ `V(ACC) = V(M₂(ℍ) × M₄(ℂ)) ≃+ ℕ × ℕ` (`ACC = C₊ ⊕ C₋`, the Mukhanov line's algebra). -/
noncomputable def VACCEquiv : VMon ACC ≃+ ℕ × ℕ :=
  prodVEquiv.trans (AddEquiv.prodCongr (rankVEquiv (D := Quaternion ℝ) (by norm_num))
    (rankVEquiv (D := ℂ) (by norm_num)))

/-- ★ `V(A_PS) = V(ℍ × ℍ × M₄(ℂ)) ≃+ ℕ × ℕ × ℕ`. -/
noncomputable def VAPSEquiv : VMon APS ≃+ ℕ × ℕ × ℕ :=
  prodVEquiv.trans (AddEquiv.prodCongr (rankDEquiv (D := Quaternion ℝ))
    (prodVEquiv.trans (AddEquiv.prodCongr (rankDEquiv (D := Quaternion ℝ))
      (rankVEquiv (D := ℂ) (by norm_num)))))

end Compatibility.NCG.KOPairing
