import CCM.Fuzzy.Clifford
import CCM.Fuzzy.RealForm
import CCM.Fuzzy.BMinusL
import CCM.Fuzzy.Fluct

/-! # The minimal twist of fuzzy (0,4) × F: the B−L fork's branch (iv), first question

Martinetti, *Twisted Standard Model and its Krein structure* (arXiv:2603.03216; read 12-16,
`Formalization/References/Martinetti_twisted_SM_Krein_2603.03216.md`). A **minimal twist** (σ-twisted spectral
triple, fence `twist` (1)) keeps `H` and `D` and enlarges the algebra to `A ⊗ ℂ²`: a twisting operator `T`
(self-adjoint, `T² = 1`, commuting with `A`) lets `(x, x')` act as `π(x)P₊ + π(x')P₋` (`rep`), and the twist is the
flip. It is **expandable** (Def. III.2) when the flip is implemented by some invertible `R`; by Prop III.8 that holds
iff `{R, T} = 0` and `[R, π(a)] = 0`, and the trace test `Tr π(a)P₊ = Tr π(a)P₋` (eq. 88) is necessary.

`[M8]` **Which `T_F`.** Martinetti's `T_F` (eq. 39) is `+1` on left-handed particles **and** antiparticles: on our
`H_F` it is `Γm` on particles and `−Γm` on antiparticles (`tF_eq_grade`), so neither the grading `Γm` nor the
particle/antiparticle split `T_pa` (`tPA`), which appears below only as a contrast.

**§1, generic.** `rep_flip` (the "if" half of Prop III.8); `trace_mul_eq_zero_of_flip` (the trace test is
necessary); `idx_eq_zero_of_balanced` (both indices vanish when twist and grading share a factor `γ` with `γ² = 1`,
`Tr γ = 0` on which the algebra is `1`); `rep_eq_one_kron_iff` (on such a factor, `1 ⊗ Y` is in the twisted algebra
iff `Y` is in the untwisted one).

**§2, `H_F` alone** (one generation, 32 states).
* `T_F` commutes with `A_F` (`commute_piF_TFm`), `T_F² = 1`, `dim H₊ = dim H₋ = 16` (`card_tF_one`).
* ★ `trace_piF_mul_TFm`: `Tr π_F(a) T_F = 4 Tr(π_weak(a) χ)` (`= 8(Re q₀ − Re λ)`); at `p_λ` it is `−8`.
* ★★ `not_expandable_HF`: no invertible `R` exists. (Martinetti's numerical claim, now a theorem.)
* ★ `idx_HF_pLam`: the double index of `(p_λ, 0)` is `(−8, 0)`, not of the form `(x, −x)`.

**§3, our carrier** `V ⊗ (M_N ⊗ H_F)` (Clifford form, `Clifford.lean`; `vacData` is `fuzzyData` regrouped), with
`T = γ_B ⊗ 1 ⊗ T_F` (`Tcar`) and the model's grading `γ_B ⊗ 1 ⊗ Γm` (`Gcar`, `vacData_G`).
* `T` commutes with `M_N(ℂ) ⊗ A_F` (`commute_piC_Tcar`) and `T² = 1`.
* ★★ `carrier_expandable`: `R = iγ^μ ⊗ 1` (self-adjoint, `R² = 1`, `Rcar_*`) implements the flip, for each `μ`.
  `carrier_trace_test`: the trace test passes (`Tr γ_B = 0`).
* ★★ `carrier_idx_zero`: both indices vanish for every pair. Vacuity witness: `idx_HF_pLam`.

**§4, membership** (the fork's question; the 12-16 review predicted "no, by restriction").
* ★★ `BL_not_mem_carrier`, `jR_not_mem_carrier`: on our carrier, for **every** twist `γ_B ⊗ T₁` with `T₁² = 1`
  (Martinetti's included, `BL_jR_not_mem_Tcar`), neither `1 ⊗ 1 ⊗ (B−L)` nor `1 ⊗ 1 ⊗ j_R` is in the twisted algebra,
  even allowing complex combinations of `M_N(ℂ) ⊗ A_F` (`SC`). The witness functional: `A_F` puts the same `λ` on
  `ν_R` and on every antilepton (`piF_kNuR_eq_kLep`), and has no `↑R → ↓R` entry (`piF_jR_entry`).
* On `H_F` alone: B−L is out for `T_F` (`BL_not_mem_HF_TF`: `ν_R` and the right-handed antilepton share `T_F = −1`)
  and for `Γm` (`BL_not_mem_HF_grade`); `j_R` is out for every diagonal twist (`jR_not_mem_diagTwist`).
* `[VW]` `BL_mem_HF_TPA`: the particle/antiparticle twist **does** contain B−L on `H_F` alone (`λ = −3i`,
  `m = i·1₃` on the antiparticle copy). So membership is a real question; its answer depends on the twist. The
  12-16 note's "built-in contrast" was this `T_pa`, not Martinetti's `T_F`.

**§5, the twisted fluctuations of `D_B`** (12-17; closes the `[G]` of the same day).
* ★★ `oneForm_DB`: for `a = (1 ⊗ A₁, 1 ⊗ A₂)`, `b = (1 ⊗ B₁, 1 ⊗ B₂)` with `T₁² = 1` and `∇_μ`, `B_i` commuting with
  `T₁`, `a[D_B, b]_σ = Σ_μ (γ^μ ⊗ A₂[∇_μ, B₁]) P₊ + (γ^μ ⊗ A₁[∇_μ, B₂]) P₋`: the copies cross (`twComm_DB` first).
* `coeff_unique`: such a sum equals a chirality-blind `Σ_μ γ^μ ⊗ Y_μ` only if both copies equal `Y_μ` (partial
  traces against `γ^ν` and `γ^ν γ_B`).
* ★★ `twisted_fluct_no_BL`: any finite sum of twisted one-forms on our carrier (vacuum `∇_μ`, components anywhere in
  the complex span of the algebra) that equals `Σ_μ γ^μ ⊗ (F_μ ⊗ (B−L) + Z_μ)`, with `Z_μ` algebra-valued, has every
  `F_μ = 0`. The refuting test is now a theorem. `[VW]` `oneForm_diag`: diagonal pairs give the ordinary gauge
  fluctuation, so the hypothesis is met.

`[G]` Not here: the `γ_B ⊗ Φ` part (where `σ` comes from), fluctuated `∇_μ` beyond the vacuum, the twisted first-order
condition, and the Krein product. `idxPlus`/`idxMinus` are
the trace form of Connes–Moscovici's rank counts; that identification (for projections commuting with the grading)
is cited, not proved. On a finite carrier the twist is Lipschitz-regular, so this index is the finite rank count, not
Martinetti–Ouvrard's manifold index.
-/

open Matrix Compatibility.NCG
open scoped Kronecker

namespace CCM.Fuzzy.MinimalTwist

/-! ## §1  Generic: twisted representation, expandability, the trace test, the double index -/

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(1 + s T)/2`: `P₊ = proj 1 T`, `P₋ = proj (−1) T`. -/
noncomputable def proj (s : ℂ) (T : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (1 + s • T)

/-- The minimal twist's representation of `(x, x') ∈ A ⊗ ℂ²` when `π(x) = X`, `π(x') = X'`: `X P₊ + X' P₋`. -/
noncomputable def rep (T X X' : Matrix ι ι ℂ) : Matrix ι ι ℂ := X * proj 1 T + X' * proj (-1) T

theorem conj_proj {T R R' : Matrix ι ι ℂ} (hRR' : R * R' = 1) (hRT : R * T = -(T * R)) (s : ℂ) :
    R * proj s T * R' = proj (-s) T := by
  have hT : R * T * R' = -T := by rw [hRT, neg_mul, Matrix.mul_assoc, hRR', Matrix.mul_one]
  simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hRR',
    Matrix.mul_smul, Matrix.smul_mul, hT, neg_smul, smul_neg]

theorem conj_mul_of_commute {R R' X P : Matrix ι ι ℂ} (hX : R * X = X * R) : R * (X * P) * R' = X * (R * P * R') := by
  simp only [← Matrix.mul_assoc, hX]

/-- ★ **Expandability (Martinetti Prop III.8, the "if" half).** If `R` is invertible, anticommutes with `T` and
commutes with the algebra, then `R · R⁻¹` implements the flip `(x, x') ↦ (x', x)`. -/
theorem rep_flip {T R R' X X' : Matrix ι ι ℂ} (hRR' : R * R' = 1) (hRT : R * T = -(T * R))
    (hX : R * X = X * R) (hX' : R * X' = X' * R) : R * rep T X X' * R' = rep T X' X := by
  rw [rep, Matrix.mul_add, Matrix.add_mul, conj_mul_of_commute hX, conj_mul_of_commute hX', conj_proj hRR' hRT,
    conj_proj hRR' hRT, rep, neg_neg, add_comm]

/-- ★ **The trace test is necessary (eq. 88).** If such an `R` exists, `Tr(X T) = 0` for every algebra element. -/
theorem trace_mul_eq_zero_of_flip {T R R' X : Matrix ι ι ℂ} (hR'R : R' * R = 1) (hRR' : R * R' = 1)
    (hRT : R * T = -(T * R)) (hX : R * X = X * R) : trace (X * T) = 0 := by
  have h1 : R * (X * T) * R' = -(X * T) := by
    rw [conj_mul_of_commute hX, hRT, neg_mul, Matrix.mul_assoc, hRR', Matrix.mul_one, Matrix.mul_neg]
  have h2 : trace (R * (X * T) * R') = trace (X * T) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR'R, Matrix.one_mul]
  rw [h1, trace_neg] at h2
  exact (CharZero.neg_eq_self_iff).mp h2

theorem trace_mul_proj (s : ℂ) (T X : Matrix ι ι ℂ) :
    trace (X * proj s T) = (1 / 2 : ℂ) * (trace X + s * trace (X * T)) := by
  simp only [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, trace_smul, trace_add, smul_eq_mul]

/-- The trace test, `Tr π(x) P₊ = Tr π(x) P₋`, is `Tr(X T) = 0`. -/
theorem trace_test_iff (T X : Matrix ι ι ℂ) :
    trace (X * proj 1 T) = trace (X * proj (-1) T) ↔ trace (X * T) = 0 := by
  rw [trace_mul_proj, trace_mul_proj]
  constructor <;> intro h <;> linear_combination h

theorem proj_add_proj (T : Matrix ι ι ℂ) : proj 1 T + proj (-1) T = 1 := by
  simp only [proj, one_smul, neg_smul, ← smul_add]
  rw [add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (1 : Matrix ι ι ℂ), smul_smul]
  norm_num

theorem rep_self (T X : Matrix ι ι ℂ) : rep T X X = X := by
  rw [rep, ← Matrix.mul_add, proj_add_proj, Matrix.mul_one]

/-- The double index of the minimal twist, as traces. For a projection `e = π(p, p')` that commutes with the
grading `G`, `Index±[e] = rank(e P_G±) − rank(σ(e) P_G∓)` (Connes–Moscovici, *Type III and spectral triples*
§3, in finite dimensions), and the rank of a projection is its trace. -/
noncomputable def idxPlus (T G X X' : Matrix ι ι ℂ) : ℂ :=
  trace (rep T X X' * proj 1 G) - trace (rep T X' X * proj (-1) G)

noncomputable def idxMinus (T G X X' : Matrix ι ι ℂ) : ℂ :=
  trace (rep T X X' * proj (-1) G) - trace (rep T X' X * proj 1 G)

end Generic

section Kron

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem one_kron_mul_kron (M : Matrix W W ℂ) (g : Matrix V V ℂ) (N : Matrix W W ℂ) :
    ((1 : Matrix V V ℂ) ⊗ₖ M) * (g ⊗ₖ N) = g ⊗ₖ (M * N) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

/-- The trace formula behind every carrier statement: with `γ² = 1`, `Tr γ = 0` and the algebra acting as `1` on
`V`, `Tr((1 ⊗ M) · (1 + s γ⊗T₁)/2 · (1 + t γ⊗G₁)/2) = (|V|/4)(Tr M + st Tr(M T₁ G₁))`. -/
theorem trace_kron_proj (γ : Matrix V V ℂ) (hγ : γ * γ = 1) (htr : trace γ = 0) (M T₁ G₁ : Matrix W W ℂ)
    (s t : ℂ) :
    trace (((1 : Matrix V V ℂ) ⊗ₖ M) * proj s (γ ⊗ₖ T₁) * proj t (γ ⊗ₖ G₁)) =
      (Fintype.card V / 4 : ℂ) * (trace M + s * t * trace (M * T₁ * G₁)) := by
  simp only [proj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, ← mul_kronecker_mul, Matrix.one_mul, hγ, trace_smul, trace_add,
    trace_kronecker, htr, trace_one, smul_eq_mul]
  ring

/-- ★★ **The double index vanishes on a balanced Clifford factor.** If the twist and the grading share a factor
`γ` with `γ² = 1` and `Tr γ = 0`, and the algebra acts as `1` on it, both indices of every pair vanish. -/
theorem idx_eq_zero_of_balanced (γ : Matrix V V ℂ) (hγ : γ * γ = 1) (htr : trace γ = 0)
    (T₁ G₁ M M' : Matrix W W ℂ) :
    idxPlus (γ ⊗ₖ T₁) (γ ⊗ₖ G₁) (1 ⊗ₖ M) (1 ⊗ₖ M') = 0 ∧
      idxMinus (γ ⊗ₖ T₁) (γ ⊗ₖ G₁) (1 ⊗ₖ M) (1 ⊗ₖ M') = 0 := by
  simp only [idxPlus, idxMinus, rep, Matrix.add_mul, trace_add, trace_kron_proj γ hγ htr]
  constructor <;> ring

/-- The partial trace over `V`. -/
noncomputable def ptr (Z : Matrix (V × W) (V × W) ℂ) : Matrix W W ℂ := fun j j' => ∑ i, Z (i, j) (i, j')

theorem ptr_kron (g : Matrix V V ℂ) (N : Matrix W W ℂ) : ptr (g ⊗ₖ N) = trace g • N := by
  ext j j'; simp [ptr, kroneckerMap_apply, Matrix.trace, Finset.sum_mul]

theorem ptr_add (Z Z' : Matrix (V × W) (V × W) ℂ) : ptr (Z + Z') = ptr Z + ptr Z' := by
  ext j j'; simp [ptr, Finset.sum_add_distrib]

theorem ptr_smul (c : ℂ) (Z : Matrix (V × W) (V × W) ℂ) : ptr (c • Z) = c • ptr Z := by
  ext j j'; simp [ptr, Finset.mul_sum]

theorem ptr_sub (Z Z' : Matrix (V × W) (V × W) ℂ) : ptr (Z - Z') = ptr Z - ptr Z' := by
  ext j j'; simp [ptr, Finset.sum_sub_distrib]

/-- ★ **Membership on a balanced factor.** With `γ² = 1`, `Tr γ = 0`, `|V| ≠ 0` and `T₁² = 1`, an element of the
minimal twist built from `1 ⊗ M`, `1 ⊗ M'` equals `1 ⊗ Y` iff `M = M' = Y`. So `1 ⊗ Y` lies in the twisted
algebra iff `Y` lies in the untwisted one. -/
theorem rep_eq_one_kron_iff (γ : Matrix V V ℂ) (hγ : γ * γ = 1) (htr : trace γ = 0) (hV : (Fintype.card V : ℂ) ≠ 0)
    (T₁ : Matrix W W ℂ) (hT : T₁ * T₁ = 1) (M M' Y : Matrix W W ℂ) :
    rep (γ ⊗ₖ T₁) (1 ⊗ₖ M) (1 ⊗ₖ M') = 1 ⊗ₖ Y ↔ M = Y ∧ M' = Y := by
  constructor
  · intro h
    have hexp : rep (γ ⊗ₖ T₁) (1 ⊗ₖ M) (1 ⊗ₖ M') =
        (1 / 2 : ℂ) • ((1 : Matrix V V ℂ) ⊗ₖ M) + (1 / 2 : ℂ) • (γ ⊗ₖ (M * T₁)) +
          ((1 / 2 : ℂ) • ((1 : Matrix V V ℂ) ⊗ₖ M') + (-1 / 2 : ℂ) • (γ ⊗ₖ (M' * T₁))) := by
      simp only [rep, proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, one_kron_mul_kron, smul_add,
        smul_smul]
      norm_num
    rw [hexp] at h
    have h1 := congrArg ptr h
    have h2 := congrArg (fun Z => ptr ((γ ⊗ₖ (1 : Matrix W W ℂ)) * Z)) h
    simp only [ptr_add, ptr_smul, ptr_kron, trace_one, htr, zero_smul, smul_zero, add_zero, zero_add] at h1
    simp only [Matrix.mul_add, Matrix.mul_smul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hγ, ptr_add,
      ptr_smul, ptr_kron, trace_one, htr, zero_smul, smul_zero, zero_add, add_zero] at h2
    have hMT : M * T₁ = M' * T₁ := by
      ext i j
      have := congrFun (congrFun h2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      have h0 : (Fintype.card V : ℂ) * ((M * T₁) i j - (M' * T₁) i j) = 0 := by linear_combination 2 * this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hV)
    have hMM : M = M' := by
      have := congrArg (· * T₁) hMT
      simpa only [Matrix.mul_assoc, hT, Matrix.mul_one] using this
    subst hMM
    have hY : M = Y := by
      ext i j
      have := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
      have h0 : (Fintype.card V : ℂ) * (M i j - Y i j) = 0 := by linear_combination this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hV)
    exact ⟨hY, hY⟩
  · rintro ⟨rfl, rfl⟩
    exact rep_self _ _

end Kron

/-! ## §2  Martinetti's `T_F` on `H_F`, and `H_F` alone -/

/-- Right multiplication by `χ` reads the column's chirality. -/
theorem mul_chi_apply (M : HFBlock) (i j : Fin 4) :
    (M * chiralityMatrix) i j = (if j.val < 2 then 1 else -1) * M i j := by
  fin_cases j <;> simp [chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Martinetti's `T_F` (arXiv:2603.03216 eq. 39): `+1` on left-handed particles **and** antiparticles, `−1` on
right-handed ones. On `HFGen`: `χ` on the left of particles (rows carry the weak index) and on the right of
antiparticles (columns carry it). -/
noncomputable def twistTF : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) chiralityMatrix) (R_op (R := ℝ) chiralityMatrix)

/-- `T_F`'s eigenvalue on a unit. -/
def tF (k : Fin 32) : ℤ :=
  if k.val < 16 then (if (cRow k).val < 2 then 1 else -1) else (if (cCol k).val < 2 then 1 else -1)

/-- `[M8]` `T_F` is `Γm` on particles and `−Γm` on antiparticles: it is **not** the grading. -/
theorem tF_eq_grade (k : Fin 32) : tF k = if k.val < 16 then grade k else -grade k := by revert k; decide

/-- Balanced: `dim H₊ = dim H₋ = 16` (Prop III.8's first necessary condition). -/
theorem card_tF_one : (Finset.univ.filter fun k : Fin 32 => tF k = 1).card = 16 := by decide

/-- The particle/antiparticle operator `T_pa` (`+1` on particles): a **different** twist, used only as a contrast. -/
def tPA (k : Fin 32) : ℤ := if k.val < 16 then 1 else -1

noncomputable def TFm : Matrix (Fin 32) (Fin 32) ℂ := diagonal fun k => (tF k : ℂ)
noncomputable def TPAm : Matrix (Fin 32) (Fin 32) ℂ := diagonal fun k => (tPA k : ℂ)

theorem ccoef_twistTF (k : Fin 32) (X : HFGen) : ccoef k (twistTF X) = (tF k : ℂ) * ccoef k X := by
  unfold ccoef tF
  by_cases hk : k.val < 16
  · simp only [if_pos hk, twistTF, prodEnd_apply, L, LinearMap.mulLeft_apply, chi_mul_apply]; split_ifs <;> simp
  · simp only [if_neg hk, twistTF, prodEnd_apply, R_op, LinearMap.mulRight_apply, mul_chi_apply]
    split_ifs <;> simp

theorem fmat_twistTF : fmat twistTF = TFm := by
  ext v u
  simp only [fmat, dc, TFm, diagonal_apply, ccoef_twistTF, ccoef_cu]
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h]

theorem twistTF_csmul (c : ℂ) (x : HFGen) : twistTF (c • x) = c • twistTF x := by
  simp [twistTF, prodEnd_apply, L, R_op, Matrix.mul_smul, Matrix.smul_mul]

theorem piWeak_chi_comm (a : AFinite) : piWeak a * chiralityMatrix = chiralityMatrix * piWeak a := by
  rw [piWeak_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weakMat, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- `T_F` commutes with `A_F`, so it is a twisting operator for `A_F` (Martinetti §II.3). -/
theorem bimodLCCM_twistTF (a : AFinite) : bimodLCCM a * twistTF = twistTF * bimodLCCM a := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · show piWeak a * (chiralityMatrix * p.1) = chiralityMatrix * (piWeak a * p.1)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, piWeak_chi_comm]
  · show piColour a * (p.2 * chiralityMatrix) = piColour a * p.2 * chiralityMatrix
    rw [Matrix.mul_assoc]

theorem commute_piF_TFm (a : AFinite) : piF a * TFm = TFm * piF a := by
  rw [piF, ← fmat_twistTF, ← fmat_mul (bimodLCCM_csmul a), ← fmat_mul twistTF_csmul, bimodLCCM_twistTF]

theorem tF_sq (k : Fin 32) : (tF k : ℂ) * tF k = 1 := by
  have : tF k = 1 ∨ tF k = -1 := by unfold tF; split_ifs <;> simp
  rcases this with h | h <;> simp [h]

theorem TFm_mul_self : TFm * TFm = 1 := by
  rw [TFm, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext k; exact tF_sq k

/-- A weighted trace of `π_F(a)`, by copy, row and column. -/
theorem trace_piF_mul_diagonal (a : AFinite) (w : Fin 32 → ℂ) :
    trace (piF a * diagonal w) = ∑ i : Fin 4, ∑ j : Fin 4, ((piWeak a) i i * w (cIdx 0 i j) +
      (piColour a) i i * w (cIdx 1 i j)) := by
  have h : trace (piF a * diagonal w) = ∑ k, (lmat a k) (cRow k) (cRow k) * w k := by
    simp only [Matrix.trace, Matrix.diag, mul_diagonal, piF, fmat, dc_bimodL_diag]
  rw [h, ← Equiv.sum_comp cEquiv]
  simp only [cEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two, cRow_cIdx, lmat,
    if_pos (cIdx_zero_lt _ _), if_neg (cIdx_one_not_lt _ _), ← Finset.sum_add_distrib]

theorem tF_cIdx_zero (i j : Fin 4) : (tF (cIdx 0 i j) : ℂ) = if i.val < 2 then 1 else -1 := by
  simp only [tF, if_pos (cIdx_zero_lt i j), cRow_cIdx]; split_ifs <;> simp

theorem tF_cIdx_one (i j : Fin 4) : (tF (cIdx 1 i j) : ℂ) = if j.val < 2 then 1 else -1 := by
  simp only [tF, if_neg (cIdx_one_not_lt i j), cCol_cIdx]; split_ifs <;> simp

/-- ★ **The trace test on `H_F` alone**: `Tr π_F(a) T_F = 4 Tr(π_weak(a) χ)`, which is `8 (Re q₀ − Re λ)`. -/
theorem trace_piF_mul_TFm (a : AFinite) : trace (piF a * TFm) = 4 * trace (piWeak a * chiralityMatrix) := by
  rw [TFm, trace_piF_mul_diagonal]
  simp only [tF_cIdx_zero, tF_cIdx_one, Fin.sum_univ_four, Matrix.trace, Matrix.diag, mul_chi_apply]
  simp
  ring

/-- The `ℂ`-summand's projection `p_λ = (1, 0, 0)`. -/
abbrev pLam : AFinite := ((1 : ℂ), 0, 0)

theorem trace_piF_pLam_TFm : trace (piF pLam * TFm) = -8 := by
  rw [trace_piF_mul_TFm, piWeak_apply]
  simp [weakMat, chiralityMatrix, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  norm_num

/-- ★★ **`H_F` alone is not expandable** for Martinetti's `T_F`: no invertible `R` anticommutes with `T_F` and
commutes with `π_F(A_F)`, because the trace test fails at `p_λ`. -/
theorem not_expandable_HF :
    ¬ ∃ R R' : Matrix (Fin 32) (Fin 32) ℂ, R' * R = 1 ∧ R * R' = 1 ∧ R * TFm = -(TFm * R) ∧
      ∀ a, R * piF a = piF a * R := by
  rintro ⟨R, R', h1, h2, h3, h4⟩
  have := trace_mul_eq_zero_of_flip h1 h2 h3 (h4 pLam)
  rw [trace_piF_pLam_TFm] at this
  norm_num at this

theorem proj_diagonal (s : ℂ) (t : Fin 32 → ℂ) :
    proj s (diagonal t) = diagonal fun k => (1 + s * t k) / 2 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [proj, diagonal_apply]; ring
  · simp [proj, diagonal_apply, h]

/-- ★ **The double index on `H_F` alone** (vacuity witness for §3): `(p_λ, 0) ↦ (−8, 0)`. Not of the form
`(x, −x)`, so the two indices are independent here. -/
theorem idx_HF_pLam : idxPlus TFm GF (piF pLam) 0 = -8 ∧ idxMinus TFm GF (piF pLam) 0 = 0 := by
  simp only [idxPlus, idxMinus, rep, Matrix.zero_mul, add_zero, zero_add, TFm, GF, proj_diagonal, Matrix.mul_assoc,
    diagonal_mul_diagonal, trace_piF_mul_diagonal, tF_cIdx_zero, tF_cIdx_one, piWeak_apply, piColour_apply]
  simp [grade, cRow_cIdx, cCol_cIdx, cIdx_zero_lt, cIdx_one_not_lt, Fin.sum_univ_four, weakMat, colourMat]
  norm_num

/-! ## §3  The carrier `V ⊗ (M_N ⊗ H_F)` (Clifford form): expandable, trace test passes, both indices vanish -/

section Carrier

variable (N : ℕ)

/-- Martinetti's twist on our carrier: `T = γ_B ⊗ 1 ⊗ T_F`. -/
noncomputable def Tcar : Matrix (Fin 4 × ((Fin N × Fin N) × Fin 32)) (Fin 4 × ((Fin N × Fin N) × Fin 32)) ℂ :=
  gamB ⊗ₖ ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ TFm)

/-- The grading of the Clifford-form model, `γ_B ⊗ 1 ⊗ Γm` (`(vacData …).G`, `vacData_G`). -/
noncomputable def Gcar : Matrix (Fin 4 × ((Fin N × Fin N) × Fin 32)) (Fin 4 × ((Fin N × Fin N) × Fin 32)) ℂ :=
  gamB ⊗ₖ (fiberMF N).G

theorem vacData_G (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hL : ∀ μ, (L μ)ᴴ = -L μ) {D : HFGen →ₗ[ℝ] HFGen}
    (h : IsCCMDirac D) : (vacData N L hL D h).G = Gcar N := rfl

/-- The candidate `R = iγ^μ ⊗ 1 ⊗ 1` (Martinetti's `R = γ^a ⊗ I` for the SM, eq. 104; our gammas square to `−1`). -/
noncomputable def Rcar (μ : Fin 4) :
    Matrix (Fin 4 × ((Fin N × Fin N) × Fin 32)) (Fin 4 × ((Fin N × Fin N) × Fin 32)) ℂ :=
  (Complex.I • gam μ) ⊗ₖ (1 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)

theorem trace_gamB : trace gamB = 0 := by simp [gamB, Matrix.trace, Fin.sum_univ_four]

theorem kron_neg_left' {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext; simp [kroneckerMap_apply]

theorem I_gam_conjTranspose (μ : Fin 4) : (Complex.I • gam μ)ᴴ = Complex.I • gam μ := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [gam, Matrix.conjTranspose_apply])

theorem I_gam_sq (μ : Fin 4) : (Complex.I • gam μ) * (Complex.I • gam μ) = 1 := by
  fin_cases μ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [gam, Matrix.mul_apply, Fin.sum_univ_four])

theorem Rcar_conjTranspose (μ : Fin 4) : (Rcar N μ)ᴴ = Rcar N μ := by
  rw [Rcar, conjTranspose_kronecker, I_gam_conjTranspose, conjTranspose_one]

theorem Rcar_mul_self (μ : Fin 4) : Rcar N μ * Rcar N μ = 1 := by
  rw [Rcar, ← mul_kronecker_mul, I_gam_sq, Matrix.one_mul, one_kronecker_one]

theorem Rcar_anticomm (μ : Fin 4) : Rcar N μ * Tcar N = -(Tcar N * Rcar N μ) := by
  have h : gam μ * gamB = -(gamB * gam μ) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact gamB_anticomm μ)
  rw [Rcar, Tcar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.smul_mul, Matrix.mul_smul, h, smul_neg,
    Matrix.one_mul, Matrix.mul_one, kron_neg_left']

theorem Rcar_comm (μ : Fin 4) (M : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    Rcar N μ * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ M) = (1 ⊗ₖ M) * Rcar N μ := by
  rw [Rcar, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

/-- `T` commutes with the algebra, so it is a twisting operator for `M_N(ℂ) ⊗ A_F`. -/
theorem commute_piC_Tcar (m : Matrix (Fin N) (Fin N) ℂ) (a : AFinite) : piC m a * Tcar N = Tcar N * piC m a := by
  simp only [piC, pM, Tcar, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, commute_piF_TFm]

theorem Tcar_mul_self : Tcar N * Tcar N = 1 := by
  rw [Tcar, ← mul_kronecker_mul, gamB_sq, ← mul_kronecker_mul, Matrix.one_mul, TFm_mul_self, one_kronecker_one,
    one_kronecker_one]

/-- ★★ **Our carrier is expandable**: `R = iγ^μ ⊗ 1` implements the flip on every pair, for each `μ`. -/
theorem carrier_expandable (μ : Fin 4) (M M' : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    Rcar N μ * rep (Tcar N) (1 ⊗ₖ M) (1 ⊗ₖ M') * Rcar N μ = rep (Tcar N) (1 ⊗ₖ M') (1 ⊗ₖ M) :=
  rep_flip (Rcar_mul_self N μ) (Rcar_anticomm N μ) (Rcar_comm N μ M) (Rcar_comm N μ M')

/-- The trace test passes on the carrier, for every operator acting as `1` on `V`. -/
theorem carrier_trace_test (M : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    trace (((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ M) * Tcar N) = 0 := by
  rw [Tcar, one_kron_mul_kron, trace_kronecker, trace_gamB, zero_mul]

/-- ★★ **Both indices vanish on the carrier**, for every pair, against the model's own grading. -/
theorem carrier_idx_zero (M M' : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    idxPlus (Tcar N) (Gcar N) (1 ⊗ₖ M) (1 ⊗ₖ M') = 0 ∧ idxMinus (Tcar N) (Gcar N) (1 ⊗ₖ M) (1 ⊗ₖ M') = 0 :=
  idx_eq_zero_of_balanced gamB gamB_sq trace_gamB _ _ M M'

end Carrier

/-! ## §4  Membership: B−L and `j_R` -/

/-- Entries of a block-left action, by copy, row and column. -/
theorem fmat_prodL_cIdx (X Y : HFBlock) (c c' : Fin 2) (i j i' j' : Fin 4) :
    fmat (prodEnd (L (R := ℝ) X) (L (R := ℝ) Y)) (cIdx c' i' j') (cIdx c i j) =
      if c' = c ∧ j' = j then (if c = 0 then X else Y) i' i else 0 := by
  simp only [fmat, dc, cu_cIdx]
  fin_cases c <;> fin_cases c' <;>
    simp [ccoef, cIdx_zero_lt, cIdx_one_not_lt, cRow_cIdx, cCol_cIdx, prodEnd_apply, L, Matrix.mul_apply,
      Matrix.single_apply, eq_comm] <;>
    (by_cases hj : j = j' <;> simp [hj, Finset.sum_ite_eq])

/-- B−L's operator on `H_F` (through `ACC`'s action). -/
noncomputable def XBL : Matrix (Fin 32) (Fin 32) ℂ := fmat (bimodLCC ((0, Complex.I • bMinusL) : ACC))

/-- Right isospin `j_R = (0, j, 0) ∈ A_PS` on `H_F`. -/
noncomputable def XjR : Matrix (Fin 32) (Fin 32) ℂ := fmat (bimodLPS ((0, jQuat, 0) : APS))

theorem piF_eq_fmat (a : AFinite) :
    piF a = fmat (prodEnd (L (R := ℝ) (piWeak a)) (L (R := ℝ) (piColour a))) := rfl

/-- The `ν_R`-type particle unit (row `↑R`, column 0). -/
abbrev kNuR : Fin 32 := cIdx 0 2 0
/-- The antilepton units (row 0 = the lepton slot, column `j`). -/
abbrev kLep (j : Fin 4) : Fin 32 := cIdx 1 0 j

/-- `A_F` puts the same `λ` on `ν_R` and on every antilepton. -/
theorem piF_kNuR_eq_kLep (a : AFinite) (j : Fin 4) : piF a kNuR kNuR = piF a (kLep j) (kLep j) := by
  rw [piF_eq_fmat, fmat_prodL_cIdx, fmat_prodL_cIdx, piWeak_apply, piColour_apply]
  simp [weakMat, colourMat]

theorem XBL_kNuR : XBL kNuR kNuR = 0 := by
  rw [XBL, bimodLCC, fmat_prodL_cIdx, m2hMat_zero]; simp

theorem XBL_kLep (j : Fin 4) : XBL (kLep j) (kLep j) = -3 * Complex.I := by
  rw [XBL, bimodLCC, fmat_prodL_cIdx]; simp [bMinusL]; ring

/-- `A_F` has no `↑R → ↓R` entry: it puts `diag(λ, λ̄)` on the right-handed rows. -/
theorem piF_jR_entry (a : AFinite) : piF a (cIdx 0 3 0) (cIdx 0 2 0) = 0 := by
  rw [piF_eq_fmat, fmat_prodL_cIdx, piWeak_apply]; simp [weakMat]

theorem XjR_entry : XjR (cIdx 0 3 0) (cIdx 0 2 0) = -1 := by
  rw [XjR, bimodLPS, fmat_prodL_cIdx, quatM2_jQuat]; simp [weakPSMat, qJ]

/-- The complex span of `π_F(A_F)`. -/
noncomputable def SF : Submodule ℂ (Matrix (Fin 32) (Fin 32) ℂ) := Submodule.span ℂ (Set.range piF)

theorem SF_kNuR_eq_kLep {Z : Matrix (Fin 32) (Fin 32) ℂ} (hZ : Z ∈ SF) (j : Fin 4) :
    Z kNuR kNuR = Z (kLep j) (kLep j) := by
  induction hZ using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact piF_kNuR_eq_kLep a j
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_apply]; rw [hx, hy]
  | smul c x _ hx => simp only [Matrix.smul_apply, smul_eq_mul]; rw [hx]

theorem SF_jR_entry {Z : Matrix (Fin 32) (Fin 32) ℂ} (hZ : Z ∈ SF) : Z (cIdx 0 3 0) (cIdx 0 2 0) = 0 := by
  induction hZ using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact piF_jR_entry a
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_apply]; rw [hx, hy, add_zero]
  | smul c x _ hx => simp only [Matrix.smul_apply, smul_eq_mul]; rw [hx, mul_zero]

/-! ### `H_F` alone -/

theorem rep_diagonal_apply (t : Fin 32 → ℂ) (X X' : Matrix (Fin 32) (Fin 32) ℂ) (v u : Fin 32) :
    rep (diagonal t) X X' v u = X v u * ((1 + t u) / 2) + X' v u * ((1 + -1 * t u) / 2) := by
  simp [rep, proj_diagonal, mul_diagonal]

/-- ★ **B−L is not in any diagonal twist of `A_F` on `H_F` that puts `ν_R` and an antilepton in the same
sector** (even allowing complex combinations). -/
theorem BL_not_mem_diagTwist (t : Fin 32 → ℂ) (j : Fin 4) (ht : t kNuR = t (kLep j)) :
    ∀ X ∈ SF, ∀ X' ∈ SF, rep (diagonal t) X X' ≠ XBL := by
  intro X hX X' hX' h
  have e1 := congrFun (congrFun h kNuR) kNuR
  have e2 := congrFun (congrFun h (kLep j)) (kLep j)
  rw [rep_diagonal_apply, XBL_kNuR] at e1
  rw [rep_diagonal_apply, XBL_kLep, ← ht, ← SF_kNuR_eq_kLep hX j, ← SF_kNuR_eq_kLep hX' j, e1] at e2
  have : (3 : ℂ) * Complex.I = 0 := by linear_combination e2
  simp at this

/-- ★ **Martinetti's `T_F` on `H_F` alone: B−L is out.** `ν_R` and the right-handed antilepton share `T_F = −1`. -/
theorem BL_not_mem_HF_TF : ∀ X ∈ SF, ∀ X' ∈ SF, rep TFm X X' ≠ XBL :=
  BL_not_mem_diagTwist _ 2 (by simp [tF, cRow_cIdx, cCol_cIdx, cIdx_zero_lt, cIdx_one_not_lt])

/-- The grading twist on `H_F` alone: B−L is out too. -/
theorem BL_not_mem_HF_grade : ∀ X ∈ SF, ∀ X' ∈ SF, rep GF X X' ≠ XBL :=
  BL_not_mem_diagTwist _ 0 (by simp [grade, cRow_cIdx, cCol_cIdx, cIdx_zero_lt, cIdx_one_not_lt])

/-- ★ **`j_R` is not in any diagonal twist of `A_F` on `H_F`.** -/
theorem jR_not_mem_diagTwist (t : Fin 32 → ℂ) : ∀ X ∈ SF, ∀ X' ∈ SF, rep (diagonal t) X X' ≠ XjR := by
  intro X hX X' hX' h
  have e := congrFun (congrFun h (cIdx 0 3 0)) (cIdx 0 2 0)
  rw [rep_diagonal_apply, XjR_entry, SF_jR_entry hX, SF_jR_entry hX'] at e
  norm_num at e

/-- B−L's preimage under the particle/antiparticle twist: `λ = −3i`, `m = i·1₃`. -/
abbrev aBL : AFinite := (-3 * Complex.I, 0, Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ))

theorem colourMat_aBL : colourMat (-3 * Complex.I) (Complex.I • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
    Complex.I • bMinusL := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, bMinusL] <;> ring

/-- `[VW]` **The contrast: the particle/antiparticle twist `T_pa` does contain B−L** on `H_F` alone,
`rep T_pa (π_F 0) (π_F aBL) = B−L`. So membership is a real question, and the answer depends on the twist. -/
theorem BL_mem_HF_TPA : rep TPAm (piF 0) (piF aBL) = XBL := by
  ext v u
  obtain ⟨⟨c', i', j'⟩, rfl⟩ := cEquiv.surjective v
  obtain ⟨⟨c, i, j⟩, rfl⟩ := cEquiv.surjective u
  simp only [cEquiv, Equiv.coe_fn_mk, TPAm, rep_diagonal_apply, XBL, bimodLCC, piF_eq_fmat, fmat_prodL_cIdx,
    m2hMat_zero, piWeak_apply, piColour_apply, colourMat_aBL]
  fin_cases c <;> fin_cases c' <;> simp [tPA, cIdx_zero_lt, cIdx_one_not_lt, weakMat, map_zero]
  all_goals (intro _; fin_cases i <;> fin_cases i' <;> simp)

/-! ### The carrier -/

section CarrierMembership

variable (N : ℕ)

/-- The complex span of the algebra `M_N(ℂ) ⊗ A_F` on the fiber. -/
noncomputable def SC : Submodule ℂ (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
  Submodule.span ℂ (Set.range fun x : Matrix (Fin N) (Fin N) ℂ × AFinite => pM x.1 x.2)

theorem SC_ptr_mem {Z : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hZ : Z ∈ SC N) :
    ptr Z ∈ SF := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx
    show ptr (pM m a) ∈ SF
    rw [pM, ptr_kron]
    exact SF.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
  | zero =>
    have : ptr (0 : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) = 0 := by ext; simp [ptr]
    rw [this]; exact SF.zero_mem
  | add x y _ _ hx hy => rw [ptr_add]; exact SF.add_mem hx hy
  | smul c x _ hx => rw [ptr_smul]; exact SF.smul_mem c hx

/-- ★★ **B−L is not in the minimal twist of our carrier**, for any twist `γ_B ⊗ T₁` with `T₁² = 1`, Martinetti's
included (`T₁ = 1 ⊗ T_F`), and even allowing complex combinations of the algebra. -/
theorem BL_not_mem_carrier (hN : N ≠ 0)
    (T₁ : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (hT : T₁ * T₁ = 1) :
    ∀ M ∈ SC N, ∀ M' ∈ SC N,
      rep (gamB ⊗ₖ T₁) (1 ⊗ₖ M) (1 ⊗ₖ M') ≠ 1 ⊗ₖ ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ XBL) := by
  intro M hM M' hM' h
  obtain ⟨hMY, -⟩ := (rep_eq_one_kron_iff gamB gamB_sq trace_gamB (by norm_num) T₁ hT M M' _).mp h
  have hp := SC_ptr_mem N hM
  rw [hMY, ptr_kron, trace_one] at hp
  have e := SF_kNuR_eq_kLep hp 0
  simp only [Matrix.smul_apply, smul_eq_mul, XBL_kNuR, XBL_kLep, mul_zero] at e
  have : (Fintype.card (Fin N × Fin N) : ℂ) * (3 * Complex.I) = 0 := by linear_combination e
  simp [hN] at this

/-- ★★ **`j_R` is not in the minimal twist of our carrier** either. -/
theorem jR_not_mem_carrier (hN : N ≠ 0)
    (T₁ : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (hT : T₁ * T₁ = 1) :
    ∀ M ∈ SC N, ∀ M' ∈ SC N,
      rep (gamB ⊗ₖ T₁) (1 ⊗ₖ M) (1 ⊗ₖ M') ≠ 1 ⊗ₖ ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ XjR) := by
  intro M hM M' hM' h
  obtain ⟨hMY, -⟩ := (rep_eq_one_kron_iff gamB gamB_sq trace_gamB (by norm_num) T₁ hT M M' _).mp h
  have hp := SC_ptr_mem N hM
  rw [hMY, ptr_kron, trace_one] at hp
  have e := SF_jR_entry hp
  simp only [Matrix.smul_apply, smul_eq_mul, XjR_entry] at e
  simp [hN] at e

theorem TFcar_sq : ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ TFm) * (1 ⊗ₖ TFm) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, TFm_mul_self, one_kronecker_one]

/-- Martinetti's twist of our carrier, `T = γ_B ⊗ 1 ⊗ T_F`: B−L and `j_R` are both out. -/
theorem BL_jR_not_mem_Tcar (hN : N ≠ 0) :
    (∀ M ∈ SC N, ∀ M' ∈ SC N, rep (Tcar N) (1 ⊗ₖ M) (1 ⊗ₖ M') ≠ 1 ⊗ₖ (1 ⊗ₖ XBL)) ∧
      (∀ M ∈ SC N, ∀ M' ∈ SC N, rep (Tcar N) (1 ⊗ₖ M) (1 ⊗ₖ M') ≠ 1 ⊗ₖ (1 ⊗ₖ XjR)) :=
  ⟨BL_not_mem_carrier N hN _ (TFcar_sq N), jR_not_mem_carrier N hN _ (TFcar_sq N)⟩

end CarrierMembership

/-! ## §5  The twisted fluctuations of `D_B` (closes the 12-17 `[G]`) -/

section Fluct

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The base part of the Clifford-form Dirac operator, `D_B = Σ_μ γ^μ ⊗ ∇_μ` (`cliffD` without `γ_B ⊗ Φ`). -/
noncomputable def DB (nab : Fin 4 → Matrix κ κ ℂ) : Matrix (Fin 4 × κ) (Fin 4 × κ) ℂ := ∑ μ, gam μ ⊗ₖ nab μ

/-- The twisted commutator `[D, b]_σ = D b − σ(b) D`, for `b = (1 ⊗ B₁, 1 ⊗ B₂)` and `σ` the flip. -/
noncomputable def twComm (T D : Matrix (Fin 4 × κ) (Fin 4 × κ) ℂ) (B₁ B₂ : Matrix κ κ ℂ) :
    Matrix (Fin 4 × κ) (Fin 4 × κ) ℂ :=
  D * rep T (1 ⊗ₖ B₁) (1 ⊗ₖ B₂) - rep T (1 ⊗ₖ B₂) (1 ⊗ₖ B₁) * D

theorem gam_mul_gamB (μ : Fin 4) : gam μ * gamB = -(gamB * gam μ) :=
  eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact gamB_anticomm μ)

theorem gamKron_anticomm (μ : Fin 4) {C T₁ : Matrix κ κ ℂ} (hC : C * T₁ = T₁ * C) :
    (gam μ ⊗ₖ C) * (gamB ⊗ₖ T₁) = -((gamB ⊗ₖ T₁) * (gam μ ⊗ₖ C)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, gam_mul_gamB, hC, kron_neg_left']

theorem anticomm_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {X T : Matrix ι ι ℂ} (h : X * T = -(T * X))
    (s : ℂ) : proj s T * X = X * proj (-s) T := by
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, neg_smul, Matrix.mul_neg, h, smul_neg]
  module

theorem proj_mul_proj_same {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T * T = 1) {s : ℂ}
    (hs : s * s = 1) : proj s T * proj s T = proj s T := by
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_smul, hT]
  match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * hs

theorem proj_mul_proj_opp {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℂ} (hT : T * T = 1) {s : ℂ}
    (hs : s * s = 1) : proj s T * proj (-s) T = 0 := by
  simp only [proj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, smul_smul, hT, neg_mul]
  match_scalars <;> first | ring1 | linear_combination (-1 / 4 : ℂ) * hs

theorem DB_anticomm (nab : Fin 4 → Matrix κ κ ℂ) {T₁ : Matrix κ κ ℂ} (hnab : ∀ μ, nab μ * T₁ = T₁ * nab μ) :
    DB nab * (gamB ⊗ₖ T₁) = -((gamB ⊗ₖ T₁) * DB nab) := by
  rw [DB, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => gamKron_anticomm μ (hnab μ)

theorem kron_sub_right' {ι κ' μ ν : Type*} (A : Matrix ι κ' ℂ) (B C : Matrix μ ν ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext; simp [kroneckerMap_apply, mul_sub]

theorem DB_comm_one_kron (nab : Fin 4 → Matrix κ κ ℂ) (B : Matrix κ κ ℂ) :
    DB nab * ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ B) - (1 ⊗ₖ B) * DB nab = ∑ μ, gam μ ⊗ₖ (nab μ * B - B * nab μ) := by
  simp only [DB, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, kron_sub_right']

/-- ★ **The twisted commutator with `D_B`.** `[D_B, b]_σ = Σ_μ (γ^μ ⊗ [∇_μ, B₁]) P₊ + (γ^μ ⊗ [∇_μ, B₂]) P₋`. -/
theorem twComm_DB (nab : Fin 4 → Matrix κ κ ℂ) {T₁ : Matrix κ κ ℂ} (hnab : ∀ μ, nab μ * T₁ = T₁ * nab μ)
    (B₁ B₂ : Matrix κ κ ℂ) :
    twComm (gamB ⊗ₖ T₁) (DB nab) B₁ B₂ = ∑ μ, ((gam μ ⊗ₖ (nab μ * B₁ - B₁ * nab μ)) * proj 1 (gamB ⊗ₖ T₁) +
      (gam μ ⊗ₖ (nab μ * B₂ - B₂ * nab μ)) * proj (-1) (gamB ⊗ₖ T₁)) := by
  set T := gamB ⊗ₖ T₁
  set D := DB nab
  have hDT : D * T = -(T * D) := DB_anticomm nab hnab
  have h1 : proj 1 T * D = D * proj (-1) T := anticomm_proj hDT 1
  have h2 : proj (-1) T * D = D * proj 1 T := by have := anticomm_proj hDT (-1); rwa [neg_neg] at this
  have e : twComm T D B₁ B₂ = (D * (1 ⊗ₖ B₁) - (1 ⊗ₖ B₁) * D) * proj 1 T +
      (D * (1 ⊗ₖ B₂) - (1 ⊗ₖ B₂) * D) * proj (-1) T := by
    simp only [twComm, rep, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, h1, h2]
    abel
  rw [e, DB_comm_one_kron, DB_comm_one_kron, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]

/-- ★★ **The twisted one-form identity.** For `a = (1 ⊗ A₁, 1 ⊗ A₂)`, `b = (1 ⊗ B₁, 1 ⊗ B₂)`, with `T₁² = 1` and
`∇_μ`, `B_i` commuting with `T₁`: `a[D_B, b]_σ = Σ_μ (γ^μ ⊗ A₂[∇_μ, B₁]) P₊ + (γ^μ ⊗ A₁[∇_μ, B₂]) P₋`. The copies
cross: `A₂` meets `B₁`. -/
theorem oneForm_DB (nab : Fin 4 → Matrix κ κ ℂ) {T₁ : Matrix κ κ ℂ} (hT : T₁ * T₁ = 1)
    (hnab : ∀ μ, nab μ * T₁ = T₁ * nab μ) (A₁ A₂ B₁ B₂ : Matrix κ κ ℂ) (hB₁ : B₁ * T₁ = T₁ * B₁)
    (hB₂ : B₂ * T₁ = T₁ * B₂) :
    rep (gamB ⊗ₖ T₁) (1 ⊗ₖ A₁) (1 ⊗ₖ A₂) * twComm (gamB ⊗ₖ T₁) (DB nab) B₁ B₂ =
      ∑ μ, ((gam μ ⊗ₖ (A₂ * (nab μ * B₁ - B₁ * nab μ))) * proj 1 (gamB ⊗ₖ T₁) +
        (gam μ ⊗ₖ (A₁ * (nab μ * B₂ - B₂ * nab μ))) * proj (-1) (gamB ⊗ₖ T₁)) := by
  set T := gamB ⊗ₖ T₁
  have hTT : T * T = 1 := by
    rw [← mul_kronecker_mul, gamB_sq, hT, one_kronecker_one]
  have hC : ∀ B : Matrix κ κ ℂ, B * T₁ = T₁ * B → ∀ μ,
      (nab μ * B - B * nab μ) * T₁ = T₁ * (nab μ * B - B * nab μ) := by
    intro B hB μ
    calc (nab μ * B - B * nab μ) * T₁ = nab μ * (B * T₁) - B * (nab μ * T₁) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (nab μ * T₁) * B - (B * T₁) * nab μ := by
          rw [hB, hnab, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hnab, hB]
      _ = T₁ * (nab μ * B - B * nab μ) := by
          rw [hnab, hB, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have p11 : proj 1 T * proj 1 T = proj 1 T := proj_mul_proj_same hTT (by norm_num)
  have pmm : proj (-1) T * proj (-1) T = proj (-1) T := proj_mul_proj_same hTT (by norm_num)
  have p1m : proj 1 T * proj (-1) T = 0 := proj_mul_proj_opp hTT (by norm_num)
  have pm1 : proj (-1) T * proj 1 T = 0 := by
    have := proj_mul_proj_opp hTT (s := -1) (by norm_num); rwa [neg_neg] at this
  -- moving `P_s` past `γ^μ ⊗ C` flips its sign
  have mv : ∀ (A : Matrix κ κ ℂ) (C : Matrix κ κ ℂ), C * T₁ = T₁ * C → ∀ (s t : ℂ) (μ : Fin 4),
      ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A) * proj s T * ((gam μ ⊗ₖ C) * proj t T) =
        (gam μ ⊗ₖ (A * C)) * (proj (-s) T * proj t T) := by
    intro A C hc s t μ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (proj s T), anticomm_proj (gamKron_anticomm μ hc) s,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, one_kron_mul_kron, Matrix.mul_assoc]
  rw [twComm_DB nab hnab, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [rep, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, mv _ _ (hC B₁ hB₁ μ), mv _ _ (hC B₁ hB₁ μ),
    mv _ _ (hC B₂ hB₂ μ), mv _ _ (hC B₂ hB₂ μ)]
  simp only [neg_neg, p11, pmm, p1m, pm1, Matrix.mul_zero, add_zero, zero_add]

/-- `[VW]` **The hypothesis of `twisted_fluct_no_BL` is met.** A diagonal pair `a = (A, A)`, `b = (B, B)` gives the
ordinary, chirality-blind fluctuation `Σ_μ γ^μ ⊗ A[∇_μ, B]`: the usual gauge sector arises this way. -/
theorem oneForm_diag (nab : Fin 4 → Matrix κ κ ℂ) {T₁ : Matrix κ κ ℂ} (hT : T₁ * T₁ = 1)
    (hnab : ∀ μ, nab μ * T₁ = T₁ * nab μ) (A B : Matrix κ κ ℂ) (hB : B * T₁ = T₁ * B) :
    rep (gamB ⊗ₖ T₁) (1 ⊗ₖ A) (1 ⊗ₖ A) * twComm (gamB ⊗ₖ T₁) (DB nab) B B =
      ∑ μ, gam μ ⊗ₖ (A * (nab μ * B - B * nab μ)) := by
  rw [oneForm_DB nab hT hnab A A B B hB hB]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Matrix.mul_add, proj_add_proj, Matrix.mul_one]

/-! ### Uniqueness of the coefficients on the Clifford factor -/

theorem trace_gam_gam (ν μ : Fin 4) : trace (gam ν * gam μ) = if ν = μ then -4 else 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [gam, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem trace_gam_gam_gamB (ν μ : Fin 4) : trace (gam ν * (gam μ * gamB)) = 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [gam, gamB, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

theorem trace_gam_gamB_gam (ν μ : Fin 4) : trace (gam ν * gamB * gam μ) = 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [gam, gamB, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

theorem trace_gam_gamB_gam_gamB (ν μ : Fin 4) :
    trace (gam ν * gamB * (gam μ * gamB)) = if ν = μ then 4 else 0 := by
  fin_cases ν <;> fin_cases μ <;> simp [gam, gamB, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem ptr_sum {ι : Type*} (s : Finset ι) (Z : ι → Matrix (Fin 4 × κ) (Fin 4 × κ) ℂ) :
    ptr (∑ i ∈ s, Z i) = ∑ i ∈ s, ptr (Z i) := by
  ext j j'; simp only [ptr, Matrix.sum_apply]; rw [Finset.sum_comm]

theorem ptr_left (g h : Matrix (Fin 4) (Fin 4) ℂ) (Z : Matrix κ κ ℂ) :
    ptr ((g ⊗ₖ (1 : Matrix κ κ ℂ)) * (h ⊗ₖ Z)) = trace (g * h) • Z := by
  rw [← mul_kronecker_mul, Matrix.one_mul, ptr_kron]

theorem gamKron_proj (μ : Fin 4) (X T₁ : Matrix κ κ ℂ) (s : ℂ) :
    (gam μ ⊗ₖ X) * proj s (gamB ⊗ₖ T₁) =
      (1 / 2 : ℂ) • (gam μ ⊗ₖ X) + (s / 2) • ((gam μ * gamB) ⊗ₖ (X * T₁)) := by
  simp only [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ← mul_kronecker_mul, smul_add, smul_smul]
  congr 2; ring

theorem ptrΦ (ν μ : Fin 4) (X T₁ : Matrix κ κ ℂ) (s : ℂ) :
    ptr ((gam ν ⊗ₖ (1 : Matrix κ κ ℂ)) * ((gam μ ⊗ₖ X) * proj s (gamB ⊗ₖ T₁))) =
      if ν = μ then (-2 : ℂ) • X else 0 := by
  rw [gamKron_proj, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ptr_add, ptr_smul, ptr_smul, ptr_left,
    ptr_left, trace_gam_gam, trace_gam_gam_gamB, zero_smul, smul_zero, add_zero]
  split_ifs <;> simp [smul_smul]; norm_num

theorem ptrΨ (ν μ : Fin 4) (X T₁ : Matrix κ κ ℂ) (s : ℂ) :
    ptr (((gam ν * gamB) ⊗ₖ (1 : Matrix κ κ ℂ)) * ((gam μ ⊗ₖ X) * proj s (gamB ⊗ₖ T₁))) =
      if ν = μ then (2 * s) • (X * T₁) else 0 := by
  rw [gamKron_proj, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ptr_add, ptr_smul, ptr_smul, ptr_left,
    ptr_left, trace_gam_gamB_gam, trace_gam_gamB_gam_gamB, zero_smul, smul_zero, zero_add]
  split_ifs <;> simp [smul_smul]; ring_nf

/-- ★ **The Clifford coefficients are unique.** If `Σ_μ (γ^μ ⊗ X_μ) P₊ + (γ^μ ⊗ X'_μ) P₋ = Σ_μ γ^μ ⊗ Y_μ` (a
chirality-blind field), then `X_μ = X'_μ = Y_μ`. -/
theorem coeff_unique {T₁ : Matrix κ κ ℂ} (hT : T₁ * T₁ = 1) (X X' Y : Fin 4 → Matrix κ κ ℂ)
    (h : ∑ μ, ((gam μ ⊗ₖ X μ) * proj 1 (gamB ⊗ₖ T₁) + (gam μ ⊗ₖ X' μ) * proj (-1) (gamB ⊗ₖ T₁)) =
      ∑ μ, gam μ ⊗ₖ Y μ) (ν : Fin 4) : X ν = Y ν ∧ X' ν = Y ν := by
  have hΦ := congrArg (fun Z => ptr ((gam ν ⊗ₖ (1 : Matrix κ κ ℂ)) * Z)) h
  have hΨ := congrArg (fun Z => ptr (((gam ν * gamB) ⊗ₖ (1 : Matrix κ κ ℂ)) * Z)) h
  simp only [Matrix.mul_sum, ptr_sum, Matrix.mul_add, ptr_add, ptrΦ, ptrΨ, ptr_left, trace_gam_gam,
    trace_gam_gamB_gam, zero_smul, ite_smul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const_zero] at hΦ hΨ
  have hd : X ν * T₁ = X' ν * T₁ := by
    ext i j
    have := congrFun (congrFun hΨ i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
    linear_combination this / 2
  have hXX : X ν = X' ν := by
    have := congrArg (· * T₁) hd
    simpa only [Matrix.mul_assoc, hT, Matrix.mul_one] using this
  have hY : X ν = Y ν := by
    ext i j
    have := congrFun (congrFun hΦ i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← hXX] at this
    linear_combination -this / 4
  exact ⟨hY, hXX ▸ hY⟩

end Fluct

/-! ### On our carrier: closure, and the refuting test -/

section CarrierFluct

variable (N : ℕ)

theorem pM_mul (m m' : Matrix (Fin N) (Fin N) ℂ) (a b : AFinite) : pM m a * pM m' b = pM (m * m') (a * b) := by
  rw [pM, pM, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, piF_mul]

theorem SC_mul_mem {A C : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hA : A ∈ SC N)
    (hC : C ∈ SC N) : A * C ∈ SC N := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx
    induction hC using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨m', b⟩, rfl⟩ := hy
      show pM m a * pM m' b ∈ SC N
      rw [pM_mul]; exact Submodule.subset_span ⟨(m * m', a * b), rfl⟩
    | zero => rw [Matrix.mul_zero]; exact (SC N).zero_mem
    | add y z _ _ hy hz => rw [Matrix.mul_add]; exact (SC N).add_mem hy hz
    | smul c y _ hy => rw [Matrix.mul_smul]; exact (SC N).smul_mem c hy
  | zero => rw [Matrix.zero_mul]; exact (SC N).zero_mem
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact (SC N).add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_mul]; exact (SC N).smul_mem c hx

theorem vacNab_comm_pM (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) (m : Matrix (Fin N) (Fin N) ℂ)
    (a : AFinite) : vacNab L μ * pM m a - pM m a * vacNab L μ = pM (L μ * m - m * L μ) a := by
  rw [vacNab, pM, pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    ← kron_sub_left, adL_comm_left]

theorem SC_comm_mem (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    {B : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hB : B ∈ SC N) :
    vacNab L μ * B - B * vacNab L μ ∈ SC N := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx
    show vacNab L μ * pM m a - pM m a * vacNab L μ ∈ SC N
    rw [vacNab_comm_pM]; exact Submodule.subset_span ⟨(L μ * m - m * L μ, a), rfl⟩
  | zero => simp only [Matrix.mul_zero, Matrix.zero_mul, sub_zero]; exact (SC N).zero_mem
  | add x y _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]; exact (SC N).add_mem hx hy
  | smul c x _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; exact (SC N).smul_mem c hx

theorem vacNab_comm_TF (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4) :
    vacNab L μ * ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ TFm) = (1 ⊗ₖ TFm) * vacNab L μ := by
  rw [vacNab, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one]

theorem SC_comm_TF {B : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hB : B ∈ SC N) :
    B * ((1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) ⊗ₖ TFm) = (1 ⊗ₖ TFm) * B := by
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx
    show pM m a * _ = _ * pM m a
    rw [pM, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, commute_piF_TFm]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem SC_kNuR_eq_kLep {Z : Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ} (hZ : Z ∈ SC N)
    (j : Fin 4) (p p' : Fin N × Fin N) : Z (p, kNuR) (p', kNuR) = Z (p, kLep j) (p', kLep j) := by
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, a⟩, rfl⟩ := hx
    show pM m a (p, kNuR) (p', kNuR) = pM m a (p, kLep j) (p', kLep j)
    simp only [pM, kroneckerMap_apply]
    rw [piF_kNuR_eq_kLep a j]
  | zero => simp
  | add x y _ _ hx hy => simp only [Matrix.add_apply]; rw [hx, hy]
  | smul c x _ hx => simp only [Matrix.smul_apply, smul_eq_mul]; rw [hx]

theorem kron_sum_right' {ι : Type*} (s : Finset ι) (g : Matrix (Fin 4) (Fin 4) ℂ)
    (X : ι → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :
    ∑ k ∈ s, g ⊗ₖ X k = g ⊗ₖ ∑ k ∈ s, X k := by
  ext p q; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- ★★ **The refuting test, as a theorem: the twisted fluctuations of `D_B` carry no vector B−L field.** Take any
finite sum `Σ_k a_k [D_B, b_k]_σ` of twisted one-forms on our carrier (Martinetti's `T = γ_B ⊗ 1 ⊗ T_F`, vacuum
`∇_μ = ad(L_μ) ⊗ 1`, `a_k, b_k` with components anywhere in the complex span of `M_N(ℂ) ⊗ A_F`). If it equals a
chirality-blind field `Σ_μ γ^μ ⊗ (F_μ ⊗ (B−L) + Z_μ)`, with `Z_μ` any algebra-valued part, then every `F_μ = 0`. -/
theorem twisted_fluct_no_BL (L : Fin 4 → Matrix (Fin N) (Fin N) ℂ) {ι : Type*} (s : Finset ι)
    (A₁ A₂ B₁ B₂ : ι → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ)
    (hA₁ : ∀ k, A₁ k ∈ SC N) (hA₂ : ∀ k, A₂ k ∈ SC N) (hB₁ : ∀ k, B₁ k ∈ SC N) (hB₂ : ∀ k, B₂ k ∈ SC N)
    (F : Fin 4 → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (Z : Fin 4 → Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) (hZ : ∀ μ, Z μ ∈ SC N)
    (h : ∑ k ∈ s, rep (Tcar N) (1 ⊗ₖ A₁ k) (1 ⊗ₖ A₂ k) * twComm (Tcar N) (DB (vacNab L)) (B₁ k) (B₂ k) =
      ∑ μ, gam μ ⊗ₖ (F μ ⊗ₖ XBL + Z μ)) : ∀ μ, F μ = 0 := by
  have hT := TFcar_sq N
  set C : ι → Fin 4 → (Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ →
      Matrix ((Fin N × Fin N) × Fin 32) ((Fin N × Fin N) × Fin 32) ℂ) :=
    fun _ μ B => vacNab L μ * B - B * vacNab L μ
  have hsum : ∑ k ∈ s, rep (Tcar N) (1 ⊗ₖ A₁ k) (1 ⊗ₖ A₂ k) * twComm (Tcar N) (DB (vacNab L)) (B₁ k) (B₂ k) =
      ∑ μ, ((gam μ ⊗ₖ ∑ k ∈ s, A₂ k * (vacNab L μ * B₁ k - B₁ k * vacNab L μ)) * proj 1 (Tcar N) +
        (gam μ ⊗ₖ ∑ k ∈ s, A₁ k * (vacNab L μ * B₂ k - B₂ k * vacNab L μ)) * proj (-1) (Tcar N)) := by
    calc _ = ∑ k ∈ s, ∑ μ, ((gam μ ⊗ₖ (A₂ k * (vacNab L μ * B₁ k - B₁ k * vacNab L μ))) * proj 1 (Tcar N) +
            (gam μ ⊗ₖ (A₁ k * (vacNab L μ * B₂ k - B₂ k * vacNab L μ))) * proj (-1) (Tcar N)) :=
          Finset.sum_congr rfl fun k _ => oneForm_DB (vacNab L) hT (vacNab_comm_TF N L) (A₁ k) (A₂ k) (B₁ k)
            (B₂ k) (SC_comm_TF N (hB₁ k)) (SC_comm_TF N (hB₂ k))
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, kron_sum_right', kron_sum_right']
  rw [hsum] at h
  intro μ
  obtain ⟨hX, -⟩ := coeff_unique hT _ _ _ h μ
  have hmem : ∑ k ∈ s, A₂ k * (vacNab L μ * B₁ k - B₁ k * vacNab L μ) ∈ SC N :=
    (SC N).sum_mem fun k _ => SC_mul_mem N (hA₂ k) (SC_comm_mem N L μ (hB₁ k))
  rw [hX] at hmem
  have hF : F μ ⊗ₖ XBL ∈ SC N := by
    have := (SC N).sub_mem hmem (hZ μ); rwa [add_sub_cancel_right] at this
  ext p p'
  have e := SC_kNuR_eq_kLep N hF 0 p p'
  rw [kroneckerMap_apply, kroneckerMap_apply, XBL_kNuR, XBL_kLep] at e
  have : F μ p p' * (3 * Complex.I) = 0 := by linear_combination e
  simpa [Complex.I_ne_zero] using this

end CarrierFluct

end CCM.Fuzzy.MinimalTwist
