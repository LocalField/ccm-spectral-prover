import CCM.NCG.KOClasses
import Mathlib.Analysis.Matrix.Spectrum

/-! # Equal trace ⇒ Murray–von Neumann equivalent, and the level-1 classification of `A_F`'s projections

Step 1 of the `K₀` items left open in `KOClasses.lean` (Brody's go, 12-19).

**Proved** `[LB]` (standard axioms):
* `MvN.symm`; `MvN.trans` (for idempotent ends): MvN is an equivalence on projections of any star monoid.
* `exists_perm_of_card_eq`: two predicates on a finite type with the same number of solutions are related by
  a permutation (`Equiv.subtypeCongr`).
* `mvn_diagonal_perm`: `0/1` diagonals related by a permutation `σ` are MvN-equivalent, through
  `v = P_σ diag(d)`.
* `eigenvalues_idem`: a Hermitian idempotent's eigenvalues satisfy `λ² = λ` (`U* p U` is idempotent);
  `mvn_diagonal_eigenvalues`: `p ~ diag(λ)` through `v = diag(λ) U*`. Uses the pin's
  `Matrix.IsHermitian.spectral_theorem` and `trace_eq_sum_eigenvalues`; the eigenvalue order is not used.
* ★ `mvn_of_trace_eq`: in `Matrix n n ℂ`, for every finite `n`, Hermitian idempotents with equal trace are
  MvN-equivalent. This covers `M₃(ℂ)` (the colour factor) and `M₄(ℂ)` (the Mukhanov line's `C₋`).
* ★ `mvn_iff_coords`: two projections of `A_F` are MvN-equivalent in `A_F` **iff** their coordinates
  `(λ, Re q, tr m)` agree. With `proj_parts` the level-1 classes are `{0,1} × {0,1} × {0,…,3}` (trace of
  the colour part), and by `pairing_selfAdjoint` the pairing is a function of the class.

`[G]` **Not claimed.**
* Stabilisation and the quaternionic step: **done 12-19** in `PeelRank`, `ProjMonoid`, `K0AF` (`K₀(A_F) ≃+ ℤ³`
  with basis `[e₁], [e₂], [f₃]`) and `K0PatiSalam` (`V(C₊) ≃+ ℕ`). The 12-19 `[G]` wording "a quaternionic
  spectral theorem, found in no Lean library" asked the wrong question: rank-one peeling needs none. And the
  step was on `A_F`'s own path, not only the Mukhanov line's: `M_k(A_F)` contains `M_k(ℍ)`.
* That the trace of the colour part is the rank: true, but not stated (the classification is by trace).
-/

open Matrix

namespace Compatibility.NCG.KOPairing

theorem MvN.symm {R : Type*} [Monoid R] [StarMul R] {p q : R} (h : MvN p q) : MvN q p := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨star v, by rw [star_star]; exact h2, by rw [star_star]; exact h1⟩

theorem MvN.trans {R : Type*} [Monoid R] [StarMul R] {p r q : R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h1 : MvN p r) (h2 : MvN r q) : MvN p q := by
  obtain ⟨v, hv1, hv2⟩ := h1
  obtain ⟨w, hw1, hw2⟩ := h2
  refine ⟨w * v, ?_, ?_⟩
  · calc star (w * v) * (w * v) = star v * (star w * w) * v := by rw [StarMul.star_mul]; simp only [mul_assoc]
      _ = star v * (v * star v) * v := by rw [hw1, hv2]
      _ = (star v * v) * (star v * v) := by simp only [mul_assoc]
      _ = p := by rw [hv1, hp.eq]
  · calc (w * v) * star (w * v) = w * (v * star v) * star w := by rw [StarMul.star_mul]; simp only [mul_assoc]
      _ = w * (star w * w) * star w := by rw [hv2, hw1]
      _ = (w * star w) * (w * star w) := by simp only [mul_assoc]
      _ = q := by rw [hw2, hq.eq]

/-- Two predicates with the same number of solutions are related by a permutation. -/
theorem exists_perm_of_card_eq {n : Type*} [Fintype n] [DecidableEq n] (P Q : n → Prop)
    [DecidablePred P] [DecidablePred Q] (h : Fintype.card {i // P i} = Fintype.card {i // Q i}) :
    ∃ σ : Equiv.Perm n, ∀ j, Q (σ j) ↔ P j := by
  have h' : Fintype.card {i // ¬ P i} = Fintype.card {i // ¬ Q i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h]
  refine ⟨Equiv.subtypeCongr (Fintype.equivOfCardEq h) (Fintype.equivOfCardEq h'), fun j => ?_⟩
  by_cases hj : P j
  · have e1 : Equiv.subtypeCongr (Fintype.equivOfCardEq h) (Fintype.equivOfCardEq h') j
        = (Fintype.equivOfCardEq h ⟨j, hj⟩ : n) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_pos hj]
    rw [e1]
    exact ⟨fun _ => hj, fun _ => (Fintype.equivOfCardEq h ⟨j, hj⟩).2⟩
  · have e1 : Equiv.subtypeCongr (Fintype.equivOfCardEq h) (Fintype.equivOfCardEq h') j
        = (Fintype.equivOfCardEq h' ⟨j, hj⟩ : n) := by
      simp [Equiv.subtypeCongr, Equiv.sumCompl_symm_apply_of_neg hj]
    rw [e1]
    exact ⟨fun hq => absurd hq (Fintype.equivOfCardEq h' ⟨j, hj⟩).2, fun hp => absurd hp hj⟩

/-- Diagonal `0/1` matrices related by a permutation are MvN-equivalent, through `v = P_σ diag(d)`. -/
theorem mvn_diagonal_perm {n : Type*} [Fintype n] [DecidableEq n] (d d' : n → ℝ)
    (hd : ∀ i, d i * d i = d i) (σ : Equiv.Perm n) (hσ : ∀ j, d' (σ j) = d j) :
    MvN (diagonal fun i => (d i : ℂ)) (diagonal fun i => (d' i : ℂ)) := by
  have hdC : ∀ i, (d i : ℂ) * d i = d i := fun i => by exact_mod_cast hd i
  refine ⟨Matrix.of fun i j => if i = σ j then (d j : ℂ) else 0, ?_, ?_⟩
  · ext j k
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
    · simp only [Matrix.star_apply, Matrix.of_apply, Matrix.diagonal_apply, if_true,
        σ.injective.eq_iff]
      by_cases h : j = k
      · subst h; simp [Complex.conj_ofReal, hdC]
      · simp [h]
    · intro x _ hx
      simp [Matrix.star_apply, Matrix.of_apply, hx]
    · simp
  · ext i l
    have hd' : ∀ i, d' i = d (σ.symm i) := fun i => by rw [← hσ, Equiv.apply_symm_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
    · simp only [Matrix.star_apply, Matrix.of_apply, Matrix.diagonal_apply, Equiv.apply_symm_apply,
        if_true, hd']
      by_cases h : i = l
      · subst h; simp [Complex.conj_ofReal, hdC]
      · simp [h, Ne.symm h]
    · intro x _ hx
      have hne : ¬ i = σ x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
      simp [Matrix.of_apply, hne]
    · simp

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonalising conjugation, unfolded: `U* p U = D`. -/
theorem star_U_mul_mul_U {p : Matrix n n ℂ} (hh : p.IsHermitian) :
    star (hh.eigenvectorUnitary : Matrix n n ℂ) * p * (hh.eigenvectorUnitary : Matrix n n ℂ)
      = diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues) := by
  have hD := hh.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hD
  simpa [Unitary.coe_star] using hD

theorem U_mul_mul_star_U {p : Matrix n n ℂ} (hh : p.IsHermitian) :
    (hh.eigenvectorUnitary : Matrix n n ℂ) * diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues)
      * star (hh.eigenvectorUnitary : Matrix n n ℂ) = p := by
  have h := hh.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h.symm

/-- The eigenvalues of a Hermitian idempotent satisfy `λ² = λ`. -/
theorem eigenvalues_idem {p : Matrix n n ℂ} (hh : p.IsHermitian) (hp : IsIdempotentElem p) (i : n) :
    hh.eigenvalues i * hh.eigenvalues i = hh.eigenvalues i := by
  set U : Matrix n n ℂ := ↑hh.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hDD : diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues) * diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues)
      = diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues) := by
    rw [← star_U_mul_mul_U hh]
    calc star U * p * U * (star U * p * U) = star U * p * (U * star U) * p * U := by
          simp only [mul_assoc]
      _ = star U * p * U := by rw [hUU, mul_one, mul_assoc (star U) p p, hp.eq]
  have := congrFun (congrFun hDD i) i
  simp only [diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply] at this
  exact_mod_cast this

/-- `p` is MvN-equivalent to its eigenvalue diagonal, through `v = D U*`. -/
theorem mvn_diagonal_eigenvalues {p : Matrix n n ℂ} (hh : p.IsHermitian) (hp : IsIdempotentElem p) :
    MvN p (diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues)) := by
  set U : Matrix n n ℂ := ↑hh.eigenvectorUnitary
  set D := diagonal ((RCLike.ofReal (K := ℂ)) ∘ hh.eigenvalues)
  have hsU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hDs : star D = D := by
    simp [D, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have hDD : D * D = D := by
    ext i j
    simp only [D, diagonal_mul_diagonal, diagonal_apply]
    split_ifs with h
    · subst h; simp only [Function.comp_apply]; exact_mod_cast eigenvalues_idem hh hp i
    · rfl
  refine ⟨D * star U, ?_, ?_⟩
  · rw [StarMul.star_mul, star_star, hDs]
    calc U * D * (D * star U) = U * (D * D) * star U := by simp only [mul_assoc]
      _ = p := by rw [hDD]; exact U_mul_mul_star_U hh
  · rw [StarMul.star_mul, star_star, hDs]
    calc D * star U * (U * D) = D * (star U * U) * D := by simp only [mul_assoc]
      _ = D := by rw [hsU, mul_one, hDD]

/-- ★ **Step 1.** Hermitian idempotents of `Matrix n n ℂ` with equal trace are Murray–von Neumann
equivalent. -/
theorem mvn_of_trace_eq {p q : Matrix n n ℂ} (hph : p.IsHermitian) (hp : IsIdempotentElem p)
    (hqh : q.IsHermitian) (hq : IsIdempotentElem q) (h : p.trace = q.trace) : MvN p q := by
  set dp := hph.eigenvalues
  set dq := hqh.eigenvalues
  have hdp : ∀ i, dp i * dp i = dp i := eigenvalues_idem hph hp
  have hdq : ∀ i, dq i * dq i = dq i := eigenvalues_idem hqh hq
  have h01 : ∀ x : ℝ, x * x = x → x = 0 ∨ x = 1 := fun x hx => by
    have : x * (x - 1) = 0 := by rw [mul_sub, hx, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hsum : ∑ i, dp i = ∑ i, dq i := by
    have := h
    rw [hph.trace_eq_sum_eigenvalues, hqh.trace_eq_sum_eigenvalues] at this
    exact_mod_cast this
  have hcount : ∀ d : n → ℝ, (∀ i, d i = 0 ∨ d i = 1) →
      ∑ i, d i = (Fintype.card {i // d i = 1} : ℝ) := fun d hd => by
    rw [Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hd i with h0 | h0 <;> simp [h0]
  have hcard : Fintype.card {i // dp i = 1} = Fintype.card {i // dq i = 1} := by
    have := hsum
    rw [hcount dp (fun i => h01 _ (hdp i)), hcount dq (fun i => h01 _ (hdq i))] at this
    exact_mod_cast this
  obtain ⟨σ, hσ⟩ := exists_perm_of_card_eq (fun i => dp i = 1) (fun i => dq i = 1) hcard
  have hσ' : ∀ j, dq (σ j) = dp j := fun j => by
    have := hσ j
    rcases h01 _ (hdp j) with a | a <;> rcases h01 _ (hdq (σ j)) with b | b <;> simp_all
  have hDq : IsIdempotentElem (diagonal ((RCLike.ofReal (K := ℂ)) ∘ dq)) := by
    show _ * _ = _
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply]
    split_ifs with hij
    · subst hij; simp only [Function.comp_apply]; exact_mod_cast hdq i
    · rfl
  have h1 := mvn_diagonal_eigenvalues hph hp
  have h2 : MvN (diagonal ((RCLike.ofReal (K := ℂ)) ∘ dp)) (diagonal ((RCLike.ofReal (K := ℂ)) ∘ dq)) :=
    mvn_diagonal_perm dp dq hdp σ hσ'
  have h3 := (mvn_diagonal_eigenvalues hqh hq).symm
  exact (h1.trans hp hDq h2).trans hp hq h3

end Spectral

/-- ★ **The level-1 classification.** Two projections of `A_F` are Murray–von Neumann equivalent in
`A_F` exactly when their coordinates `(λ, Re q, tr m)` agree. With `proj_parts` the classes are
`{0,1} × {0,1} × {tr p₃}`, and by `pairing_selfAdjoint` the pairing is a function of the class. -/
theorem mvn_iff_coords {p q : AFinite} (hp : IsIdempotentElem p) (hps : star p = p)
    (hq : IsIdempotentElem q) (hqs : star q = q) :
    MvN p q ↔ p.1 = q.1 ∧ p.2.1.re = q.2.1.re ∧ p.2.2.trace = q.2.2.trace := by
  obtain ⟨hp1, hp2, hp3⟩ := proj_parts hp
  obtain ⟨hq1, hq2, hq3⟩ := proj_parts hq
  constructor
  · rintro ⟨v, hv1, hv2⟩
    have c1 : p.1 = q.1 := by
      rw [← hv1, ← hv2]; exact mul_comm _ _
    have c2 : p.2.1 = q.2.1 := by
      have a : star v.2.1 * v.2.1 = p.2.1 := congrArg (fun x : AFinite => x.2.1) hv1
      have b : v.2.1 * star v.2.1 = q.2.1 := congrArg (fun x : AFinite => x.2.1) hv2
      rw [← a, ← b, Quaternion.star_mul_self, Quaternion.self_mul_star]
    have c3 : p.2.2.trace = q.2.2.trace := by
      have a : star v.2.2 * v.2.2 = p.2.2 := congrArg (fun x : AFinite => x.2.2) hv1
      have b : v.2.2 * star v.2.2 = q.2.2 := congrArg (fun x : AFinite => x.2.2) hv2
      rw [← a, ← b]; exact Matrix.trace_mul_comm _ _
    exact ⟨c1, by rw [c2], c3⟩
  · rintro ⟨c1, c2, c3⟩
    have e2 : p.2.1 = q.2.1 := by
      rcases hp2 with a | a <;> rcases hq2 with b | b <;>
        simp_all [Quaternion.re_zero, Quaternion.re_one]
    have hph : p.2.2.IsHermitian := congrArg (fun x : AFinite => x.2.2) hps
    have hqh : q.2.2.IsHermitian := congrArg (fun x : AFinite => x.2.2) hqs
    obtain ⟨w, hw1, hw2⟩ := mvn_of_trace_eq hph hp3 hqh hq3 c3
    have s1 : star p.1 = p.1 := congrArg Prod.fst hps
    have s2 : star p.2.1 = p.2.1 := congrArg (fun x : AFinite => x.2.1) hps
    have i1 : p.1 * p.1 = p.1 := congrArg Prod.fst hp
    have i2 : p.2.1 * p.2.1 = p.2.1 := congrArg (fun x : AFinite => x.2.1) hp
    refine ⟨(p.1, p.2.1, w), ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show star p.1 * p.1 = p.1; rw [s1, i1]
      · show star p.2.1 * p.2.1 = p.2.1; rw [s2, i2]
      · exact hw1
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show p.1 * star p.1 = q.1; rw [s1, i1, c1]
      · show p.2.1 * star p.2.1 = q.2.1; rw [s2, i2, e2]
      · exact hw2

end Compatibility.NCG.KOPairing
