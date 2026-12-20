import CCM.NCG.KOSpectral
import Mathlib.Algebra.Star.StarProjection

/-! # Peeling: projections of `M_k(ℂ)` and `M_k(ℍ)` are classified by the real trace (stage Q)

Stage Q of `Formalization/References/k0_AF_generators_design.md` (agent-workspace; Brody's go 12-19). `ℍ` is
Hamilton's quaternions `Quaternion ℝ` throughout (fence `blackboard-H`).

**No spectral theorem.** For a projection `p ≠ 0`, some diagonal entry `p_ii = Σⱼ star(p_ji) p_ji` is a positive
real scalar; `w = p eᵢ / √p_ii` has `wᴴ w = 1` and `p w = w`, so `e = w wᴴ` is a rank-one projection under `p`,
`p − e` is a projection, and `reTr` drops by exactly 1. Induction gives `p = v vᴴ` with `vᴴ v = 1`. One generic
proof over `PeelEntries D`, instantiated at `ℂ` and `Quaternion ℝ`.

**Proved** `[LB]` (standard axioms):
* `PeelEntries` (a tracial real part; `x* x` a real scalar, positive for `x ≠ 0`) with instances for `ℂ` and
  `Quaternion ℝ`; `reTr`, `reTr_mul_comm` (rectangular).
* `proj_diag`, `peel_vector`; ★ `exists_isometry_aux` (any finite index type) and ★ `exists_isometry`
  (`Fin r` columns, `r = reTr p`).
* ★ `mvnRect_iff_reTr`: for projections `p ∈ M_k(D)`, `q ∈ M_l(D)`, a `w ∈ M_{l×k}(D)` with `wᴴ w = p`,
  `w wᴴ = q` exists **iff** `reTr p = reTr q`. Murray–von Neumann equivalence across levels, as in
  Rørdam–Larsen–Laustsen (`p ~₀ q`, rectangular `v`).
* `[VW]` `quat_witness` (Q-W1): `q = ½[[1, j], [−j, 1]]` is a projection MvN-equivalent to `diag(1, 0)`,
  `q ≠ diag(1, 0)`, and `q₀₁` has a `j` component, so the classification reaches projections that are not
  complex. `not_mvn_quatE_one` (Q-W2): `diag(1, 0) ≁ 1` in `M₂(ℍ)`.

`[G]` **Not claimed.** That `reTr p` is the `finrank` of `range p` (true, implied by `exists_isometry`, not
stated). The 12-19 `[G]` item "a quaternionic spectral theorem, found in no Lean library" asked the wrong
question: absence of that theorem is not on the path.
-/

open Matrix

namespace Compatibility.NCG.KOPairing

/-- What peeling uses of the entries: a tracial real part, `x* x` a real scalar, positive for `x ≠ 0`. -/
class PeelEntries (D : Type*) [Ring D] [StarRing D] [Algebra ℝ D] where
  re : D →ₗ[ℝ] ℝ
  re_mul_comm : ∀ x y : D, re (x * y) = re (y * x)
  re_algebraMap : ∀ r : ℝ, re (algebraMap ℝ D r) = r
  star_algebraMap : ∀ r : ℝ, star (algebraMap ℝ D r) = algebraMap ℝ D r
  star_mul_self_eq : ∀ x : D, star x * x = algebraMap ℝ D (re (star x * x))
  re_star_mul_self_pos : ∀ x : D, x ≠ 0 → 0 < re (star x * x)

/-- `Re` on `ℂ`, as an `ℝ`-linear map. -/
def reC : ℂ →ₗ[ℝ] ℝ where
  toFun z := z.re
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

/-- `Re` on `ℍ`, as an `ℝ`-linear map. -/
def reH : Quaternion ℝ →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

@[simp] theorem reC_apply (z : ℂ) : reC z = z.re := rfl
@[simp] theorem reH_apply (q : Quaternion ℝ) : reH q = q.re := rfl

noncomputable instance : PeelEntries ℂ where
  re := reC
  re_mul_comm x y := by rw [mul_comm]
  re_algebraMap r := by simp
  star_algebraMap r := by simp
  star_mul_self_eq x := by
    rw [reC_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; rfl
  re_star_mul_self_pos x hx := by
    rw [reC_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hx

noncomputable instance : PeelEntries (Quaternion ℝ) where
  re := reH
  re_mul_comm x y := by simp only [reH_apply, Quaternion.re_mul]; ring
  re_algebraMap r := rfl
  star_algebraMap r := Quaternion.star_coe r
  star_mul_self_eq x := by
    rw [reH_apply, Quaternion.star_mul_self, Quaternion.re_coe]; rfl
  re_star_mul_self_pos x hx := by
    rw [reH_apply, Quaternion.star_mul_self, Quaternion.re_coe]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (fun h => hx (Quaternion.normSq_eq_zero.mp h.symm))

section Peel

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [PeelEntries D]

/-- The real trace. -/
noncomputable def reTr {m : Type*} [Fintype m] (p : Matrix m m D) : ℝ := ∑ i, PeelEntries.re (p i i)

theorem reTr_mul_comm {m n : Type*} [Fintype m] [Fintype n] (v : Matrix m n D) (w : Matrix n m D) :
    reTr (v * w) = reTr (w * v) := by
  simp only [reTr, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  simp_rw [PeelEntries.re_mul_comm (v _ _)]

theorem re_star_mul_self_nonneg (x : D) : 0 ≤ PeelEntries.re (star x * x) := by
  by_cases h : x = 0
  · simp [h]
  · exact (PeelEntries.re_star_mul_self_pos x h).le

theorem conjTranspose_eq_of_proj {m : Type*} [Fintype m] {p : Matrix m m D} (hp : IsStarProjection p) : pᴴ = p :=
  hp.isSelfAdjoint

/-- The diagonal entry of a projection is the real scalar `Σⱼ |p_ji|²`. -/
theorem proj_diag {m : Type*} [Fintype m] [DecidableEq m] {p : Matrix m m D} (hp : IsStarProjection p)
    (i : m) : p i i = algebraMap ℝ D (∑ j, PeelEntries.re (star (p j i) * p j i)) := by
  have h1 : pᴴ * p = p := by rw [conjTranspose_eq_of_proj hp]; exact hp.isIdempotentElem.eq
  calc p i i = (pᴴ * p) i i := by rw [h1]
    _ = ∑ j, star (p j i) * p j i := by simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ j, algebraMap ℝ D (PeelEntries.re (star (p j i) * p j i)) :=
        Finset.sum_congr rfl fun j _ => PeelEntries.star_mul_self_eq (p j i)
    _ = _ := (map_sum (algebraMap ℝ D) _ _).symm

end Peel

section Peel2

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [PeelEntries D]

theorem reTr_zero {m : Type*} [Fintype m] : reTr (0 : Matrix m m D) = 0 := by simp [reTr]

theorem reTr_sub {m : Type*} [Fintype m] (a b : Matrix m m D) : reTr (a - b) = reTr a - reTr b := by
  simp [reTr, Finset.sum_sub_distrib]

theorem reTr_one_unit : reTr (1 : Matrix Unit Unit D) = 1 := by
  have h : (1 : D) = algebraMap ℝ D 1 := (map_one _).symm
  simp only [reTr, Fintype.sum_unique, Matrix.one_apply_eq]
  rw [h, PeelEntries.re_algebraMap]

theorem reTr_proj {m : Type*} [Fintype m] [DecidableEq m] {p : Matrix m m D} (hp : IsStarProjection p) :
    reTr p = ∑ i, ∑ j, PeelEntries.re (star (p j i) * p j i) := by
  simp only [reTr]
  exact Finset.sum_congr rfl fun i _ => by rw [proj_diag hp i, PeelEntries.re_algebraMap]

/-- A column of positive mass gives a unit vector in the range: `wᴴ w = 1`, `p w = w`. -/
theorem peel_vector {m : Type*} [Fintype m] [DecidableEq m] {p : Matrix m m D}
    (hp : IsStarProjection p) {i : m} (hpos : 0 < ∑ j, PeelEntries.re (star (p j i) * p j i)) :
    ∃ w : Matrix m Unit D, wᴴ * w = 1 ∧ p * w = w := by
  set c := ∑ j, PeelEntries.re (star (p j i) * p j i) with hc
  set s : ℝ := 1 / Real.sqrt c
  have hs : s * s * c = 1 := by
    have h := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [s]; field_simp; linarith
  have key : ∀ x : D, star (x * algebraMap ℝ D s) * (x * algebraMap ℝ D s)
      = algebraMap ℝ D (s * s) * (star x * x) := fun x => by
    rw [StarMul.star_mul, PeelEntries.star_algebraMap, map_mul]
    calc algebraMap ℝ D s * star x * (x * algebraMap ℝ D s)
        = algebraMap ℝ D s * ((star x * x) * algebraMap ℝ D s) := by simp only [mul_assoc]
      _ = algebraMap ℝ D s * (algebraMap ℝ D s * (star x * x)) := by rw [Algebra.commutes s (star x * x)]
      _ = _ := by rw [← mul_assoc]
  have hpp : p * p = p := hp.isIdempotentElem.eq
  refine ⟨Matrix.of fun a _ => p a i * algebraMap ℝ D s, ?_, ?_⟩
  · ext u u'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, key, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => PeelEntries.star_mul_self_eq (p a i), ← map_sum, ← hc,
      ← map_mul, hs, map_one]
    simp
  · ext a u
    simp only [Matrix.mul_apply, Matrix.of_apply, ← mul_assoc, ← Finset.sum_mul]
    rw [show ∑ b, p a b * p b i = (p * p) a i from rfl, hpp]

/-- ★ **Peeling.** Every projection is `v vᴴ` for an isometry `v` (`vᴴ v = 1`) whose number of columns is
`reTr p`. Induction on a natural bound for `reTr p`. -/
theorem exists_isometry_aux (N : ℕ) : ∀ {m : Type} [Fintype m] [DecidableEq m] (p : Matrix m m D),
    IsStarProjection p → reTr p ≤ N →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), (Fintype.card ι : ℝ) = reTr p ∧
      ∃ v : Matrix m ι D, vᴴ * v = 1 ∧ v * vᴴ = p := by
  have zero_case : ∀ {m : Type} [Fintype m] [DecidableEq m] (p : Matrix m m D), p = 0 →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), (Fintype.card ι : ℝ) = reTr p ∧
        ∃ v : Matrix m ι D, vᴴ * v = 1 ∧ v * vᴴ = p := by
    intro m _ _ p h0
    subst h0
    refine ⟨Empty, inferInstance, inferInstance, by simp [reTr_zero], 0, ?_, ?_⟩
    · ext x; exact x.elim
    · ext a b; simp [Matrix.mul_apply]
  have exists_pos : ∀ {m : Type} [Fintype m] [DecidableEq m] (p : Matrix m m D), p ≠ 0 →
      ∃ i, 0 < ∑ j, PeelEntries.re (star (p j i) * p j i) := by
    intro m _ _ p hne
    obtain ⟨j, i, hji⟩ : ∃ j i, p j i ≠ 0 := by
      by_contra h; push_neg at h; exact hne (Matrix.ext h)
    refine ⟨i, lt_of_lt_of_le (PeelEntries.re_star_mul_self_pos _ hji) ?_⟩
    exact Finset.single_le_sum (f := fun j => PeelEntries.re (star (p j i) * p j i))
      (fun j _ => re_star_mul_self_nonneg _) (Finset.mem_univ j)
  have reTr_pos : ∀ {m : Type} [Fintype m] [DecidableEq m] (p : Matrix m m D), IsStarProjection p →
      ∀ i, ∑ j, PeelEntries.re (star (p j i) * p j i) ≤ reTr p := by
    intro m _ _ p hp i
    rw [reTr_proj hp]
    exact Finset.single_le_sum (f := fun i => ∑ j, PeelEntries.re (star (p j i) * p j i))
      (fun i _ => Finset.sum_nonneg fun j _ => re_star_mul_self_nonneg _) (Finset.mem_univ i)
  induction N with
  | zero =>
    intro m _ _ p hp hle
    by_cases h0 : p = 0
    · exact zero_case p h0
    · obtain ⟨i, hi⟩ := exists_pos p h0
      have := reTr_pos p hp i
      push_cast at hle
      linarith
  | succ N ih =>
    intro m _ _ p hp hle
    by_cases h0 : p = 0
    · exact zero_case p h0
    obtain ⟨i, hi⟩ := exists_pos p h0
    obtain ⟨w, hww, hpw⟩ := peel_vector hp hi
    have hps : pᴴ = p := conjTranspose_eq_of_proj hp
    have hpp : p * p = p := hp.isIdempotentElem.eq
    set e := w * wᴴ with he
    have hwp : wᴴ * p = wᴴ := by
      rw [← hps, ← Matrix.conjTranspose_mul, hpw]
    have hpe : p * e = e := by rw [he, ← Matrix.mul_assoc, hpw]
    have hep : e * p = e := by rw [he, Matrix.mul_assoc, hwp]
    have hee : e * e = e := by
      rw [he, show w * wᴴ * (w * wᴴ) = w * (wᴴ * w) * wᴴ by simp only [Matrix.mul_assoc], hww, Matrix.mul_one]
    have hes : eᴴ = e := by rw [he, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hq : IsStarProjection (p - e) := by
      refine ⟨?_, ?_⟩
      · show (p - e) * (p - e) = p - e
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hpp, hpe, hep, hee]; abel
      · show star (p - e) = p - e
        rw [star_sub, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, hps, hes]
    have hreTr_e : reTr e = 1 := by rw [he, reTr_mul_comm, hww, reTr_one_unit]
    have hreTr_q : reTr (p - e) = reTr p - 1 := by rw [reTr_sub, hreTr_e]
    obtain ⟨ι', hfι', hdι', hcard', v', hv'1, hv'2⟩ :=
      ih (p - e) hq (by rw [hreTr_q]; push_cast at hle ⊢; linarith)
    have hqw : (p - e) * w = 0 := by
      rw [Matrix.sub_mul, hpw, he, Matrix.mul_assoc, hww, Matrix.mul_one, sub_self]
    have hv'w : v'ᴴ * w = 0 := by
      calc v'ᴴ * w = v'ᴴ * v' * v'ᴴ * w := by rw [hv'1, Matrix.one_mul]
        _ = v'ᴴ * ((p - e) * w) := by rw [← hv'2]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hqw, Matrix.mul_zero]
    have hwv' : wᴴ * v' = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose v', ← Matrix.conjTranspose_mul, hv'w,
        Matrix.conjTranspose_zero]
    refine ⟨ι' ⊕ Unit, inferInstance, inferInstance, ?_,
      Matrix.of fun a b => Sum.elim (fun b' => v' a b') (fun _ => w a ()) b, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_unit]; push_cast; rw [hcard', hreTr_q]; ring
    · ext b b'
      rcases b with x | u <;> rcases b' with y | u'
      · have := congrFun (congrFun hv'1 x) y
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      · have := congrFun (congrFun hv'w x) ()
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
      · have := congrFun (congrFun hwv' () ) y
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
      · have := congrFun (congrFun hww () ) ()
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    · ext a a'
      have h1 := congrFun (congrFun hv'2 a) a'
      have h2 : e a a' = w a () * star (w a' ()) := by
        simp [he, Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at h1 ⊢
      rw [h1, ← h2, Matrix.sub_apply, sub_add_cancel]

end Peel2

section Peel3

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℝ D] [PeelEntries D]

/-- ★ **Peeling**, at `Fin` levels: every projection `p ∈ M_k(D)` is `v vᴴ` with `vᴴ v = 1_r`, `r = reTr p`. -/
theorem exists_isometry {k : ℕ} {p : Matrix (Fin k) (Fin k) D} (hp : IsStarProjection p) :
    ∃ r : ℕ, (r : ℝ) = reTr p ∧ ∃ v : Matrix (Fin k) (Fin r) D, vᴴ * v = 1 ∧ v * vᴴ = p := by
  obtain ⟨ι, _, _, hcard, v, hv1, hv2⟩ := exists_isometry_aux ⌈reTr p⌉₊ p hp (Nat.le_ceil _)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, hcard, v.submatrix id e.symm, ?_, ?_⟩
  · rw [Matrix.conjTranspose_submatrix]
    have := Matrix.submatrix_mul_equiv vᴴ v e.symm (Equiv.refl (Fin k)) e.symm
    simp only [Equiv.coe_refl] at this
    rw [this, hv1, Matrix.submatrix_one_equiv]
  · rw [Matrix.conjTranspose_submatrix]
    have := Matrix.submatrix_mul_equiv v vᴴ id e.symm id
    rw [this, hv2]; rfl

/-- ★ Murray–von Neumann equivalence **across levels** is equality of the real trace. -/
theorem mvnRect_iff_reTr {k l : ℕ} {p : Matrix (Fin k) (Fin k) D} {q : Matrix (Fin l) (Fin l) D}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (∃ w : Matrix (Fin l) (Fin k) D, wᴴ * w = p ∧ w * wᴴ = q) ↔ reTr p = reTr q := by
  constructor
  · rintro ⟨w, h1, h2⟩; rw [← h1, ← h2, reTr_mul_comm]
  · intro h
    obtain ⟨r, hr, vp, hp1, hp2⟩ := exists_isometry hp
    obtain ⟨r', hr', vq, hq1, hq2⟩ := exists_isometry hq
    have hrr : r = r' := by exact_mod_cast hr.trans (h.trans hr'.symm)
    subst hrr
    refine ⟨vq * vpᴴ, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show vp * vqᴴ * (vq * vpᴴ) = vp * (vqᴴ * vq) * vpᴴ by simp only [Matrix.mul_assoc], hq1,
        Matrix.mul_one, hp2]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show vq * vpᴴ * (vp * vqᴴ) = vq * (vpᴴ * vp) * vqᴴ by simp only [Matrix.mul_assoc], hp1,
        Matrix.mul_one, hq2]

end Peel3

/-! ### Witnesses (Hamilton's quaternions) -/

/-- Q-W1's projection `q = ½[[1, j], [−j, 1]]` in `M₂(ℍ)`. -/
noncomputable def quatW : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  !![⟨1/2, 0, 0, 0⟩, ⟨0, 0, 1/2, 0⟩; ⟨0, 0, -1/2, 0⟩, ⟨1/2, 0, 0, 0⟩]

/-- `diag(1, 0)` in `M₂(ℍ)`. -/
def quatE : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) := !![1, 0; 0, 0]

theorem quatW_isStarProjection : IsStarProjection quatW := by
  refine ⟨?_, ?_⟩
  · show quatW * quatW = quatW
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [quatW, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · show star quatW = quatW
    rw [Matrix.star_eq_conjTranspose]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [quatW, Matrix.conjTranspose_apply] <;> norm_num

theorem quatE_isStarProjection : IsStarProjection quatE := by
  refine ⟨?_, ?_⟩
  · show quatE * quatE = quatE
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [quatE, Matrix.mul_apply, Fin.sum_univ_two]
  · show star quatE = quatE
    rw [Matrix.star_eq_conjTranspose]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [quatE, Matrix.conjTranspose_apply]

/-- `[VW]` **Q-W1.** A genuinely quaternionic rank-one projection: `quatW ≠ diag(1, 0)`, its off-diagonal
entry has a `j` component (so it is not in `ℂ ⊂ ℍ`), and it is MvN-equivalent to `diag(1, 0)`. -/
theorem quat_witness :
    (∃ w : Matrix (Fin 2) (Fin 2) (Quaternion ℝ), wᴴ * w = quatE ∧ w * wᴴ = quatW) ∧
      quatW ≠ quatE ∧ (quatW 0 1).imJ ≠ 0 := by
  refine ⟨(mvnRect_iff_reTr quatE_isStarProjection quatW_isStarProjection).mpr ?_, ?_, ?_⟩
  · simp [reTr, quatE, quatW, Fin.sum_univ_two, PeelEntries.re, Quaternion.re_one, Quaternion.re_zero]
    norm_num
  · intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) => (M 0 0).re) h
    simp [quatW, quatE, Quaternion.re_one] at this
  · simp [quatW]

/-- `[VW]` **Q-W2.** `diag(1, 0) ≁ 1` in `M₂(ℍ)`: real traces `1` and `2`. -/
theorem not_mvn_quatE_one :
    ¬ ∃ w : Matrix (Fin 2) (Fin 2) (Quaternion ℝ), wᴴ * w = quatE ∧ w * wᴴ = 1 := by
  rw [mvnRect_iff_reTr quatE_isStarProjection
    ⟨IsIdempotentElem.one, by simp [IsSelfAdjoint]⟩]
  simp [reTr, quatE, Fin.sum_univ_two, PeelEntries.re, Quaternion.re_one, Quaternion.re_zero]

end Compatibility.NCG.KOPairing
