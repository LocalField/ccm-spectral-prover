import CCM.NCG.Stabiliser
import CCM.NCG.Krajewski
import CCM.NCG.ElectricCharge
import CCM.NCG.Classification.Main
import CCM.NCG.GaugeStabiliser
import CCM.NCG.Orientability

/-!
# Every symmetry of the triple is a node phase (S)

Pre-registration: ccm `prereg/stabilisers_and_symmetry.md` (12-19), built on Brody's go of 12-19. Part S.

"Symmetry" is `IsTripleSym` exactly as in `Moduli.lean`: `ℂ`-linear, isometric for `frobPairGen`, bijective, and commuting
with `π(a)`, `π°(b)` (all `a, b ∈ A_F`), the grading `Γm` and the real structure `J`.

## Predictions (verbatim from the pre-registration §1, S)

- **N1 (completeness).** `IsTripleSym U ↔ ∃ u, IsUnitPhase u ∧ U = nodePhase u`. The direction (⇐) is
  `isTripleSym_nodePhase`.
  - *Refuted by* any symmetry outside the torus, for example one that mixes two entries of a node non-scalarly, or that
    mixes `ν_R` with `ν̄_R`.
- **N2.** `nodePhase` is injective on unit phases, so the symmetry group is `≃* (Fin 6 → Circle)`, a 6-torus. This matches
  the computed commutant (complex dim 12, real dim 12 with `J`, Lie algebra dim 6).
- **N3 (the full stabiliser).** For every `Y`: `IsTripleSym U ∧ U·D(Y) = D(Y)·U ↔ ∃ u, IsUnitPhase u ∧ U = nodePhase u ∧ rotY u Y = Y`.
  For generic `Y` (`IsGeneric`) this subgroup is `≃* U(1) × ℤ/2`, via `u = (s, w, s, s, w, w) ↦ (w, s)`, which is the
  group form of `rotY_eq_self_iff`. It agrees with the computed Smith form `diag(1, 1, 1, 1, 2)`.
- **N4 (vacuity: `Γm` is load-bearing, and only at `ν_R`).** The `ν_R` swap (`x₂₀ ↔ y₀₂`, identity elsewhere) is
  `ℂ`-linear, isometric and bijective, and commutes with `π`, `π°` and `J`. It does **not** commute with `Γm`, and it is
  not a node phase. `ν_R` and `ν̄_R` share one bimodule type (`Orientability.lean`); every other pair of nodes is told
  apart by `π` and `π°` alone.
- **N5 (vacuity: `π` is load-bearing).** `isoSwap` (`Moduli.lean` §6) satisfies every condition except commuting with
  `π`, and by N1 it is not a node phase. Nothing new is needed beyond citing `moduli_need_algebra`.

**Route (deviation from §2, reported).** The particle lines use rank-one projections built from `π`, `π°` and, only at
`(2, 0)` (`ν_R`), `Γm`. The antiparticle lines are not projected: they follow from `J` (`lineA`, via `U(J e) = J(U e)`
and the antilinearity of `J`). So `projA`, `projA_eq` and `comm_projA` of the pre-registration's §2.2 are not needed, and
`Γm` enters exactly one projection. `diracY_injective` already exists (`Classification`) and is reused, not restated.
-/

namespace Compatibility.NCG

open Matrix

/-! ## B1. The basis -/

noncomputable def entryBar (a b : Fin 4) : HFGen := (0, single a b 1)

theorem sum_entries (p : HFGen) :
    p = ∑ i, ∑ j, p.1 i j • entry i j + ∑ a, ∑ b, p.2 a b • entryBar a b := by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext r s <;>
    simp [entry, entryBar, Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, single_apply, Finset.sum_ite_eq',
      Finset.sum_ite_eq, ite_and]

/-! ## B2–B3. Rank-one projections on the particle entries -/

/-- The colour-column projection `π°(0, 0, E_kk)`. -/
noncomputable def prRc (k : Fin 3) (p : HFGen) : HFGen := bimodRCCM (0, 0, single k k 1) p

theorem prRc_eq (k : Fin 3) (p : HFGen) : prRc k p = (p.1 * single k.succ k.succ 1, 0) := by
  refine Prod.ext ?_ ?_
  · simp only [prRc, bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, piColour_apply]
    congr 1
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [colourMat, single_apply]
  · simp [prRc, bimodRCCM, R_op, weakMat_zero]

/-- Row projections (from `π`). -/
noncomputable def rowP (i : Fin 4) : HFGen → HFGen := ![prL0, prL1, prL2, prL3] i

/-- Column projections (from `π°`). -/
noncomputable def colP (j : Fin 4) : HFGen → HFGen := if h : j = 0 then prRlep else prRc (j.pred h)

theorem rowP_eq (i : Fin 4) (p : HFGen) :
    rowP i p = (single i i 1 * p.1, if i = 2 then single 0 0 1 * p.2 else 0) := by
  fin_cases i
  · simp [rowP, prL0_eq]
  · simp [rowP, prL1_eq]
  · simp [rowP, prL2_eq]
  · simp [rowP, prL3_eq]

theorem colP_eq (j : Fin 4) (p : HFGen) :
    colP j p = (p.1 * single j j 1, if j = 0 then p.2 * (single 2 2 1 + single 3 3 1) else 0) := by
  fin_cases j
  · simp [colP, prRlep_eq]
  · simp [colP, prRc_eq]
  · simp [colP, prRc_eq]
  · simp [colP, prRc_eq]

/-- **The rank-one projection onto particle entry `(i, j)`**; `Γm` enters only at `(2, 0)`. -/
noncomputable def projP (i j : Fin 4) (p : HFGen) : HFGen :=
  if i = 2 ∧ j = 0 then prGm (prRlep (prL2 p)) else colP j (rowP i p)

theorem projP_eq (i j : Fin 4) (p : HFGen) : projP i j p = p.1 i j • entry i j := by
  unfold projP
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [proj_nuR]; rfl
  · rw [colP_eq, rowP_eq]
    refine Prod.ext ?_ ?_
    · simp only [entry, Prod.smul_fst]
      rw [single_mul_mul_single, one_mul, mul_one]
      ext a b; simp [single_apply]
    · simp only [entry, Prod.smul_snd, smul_zero]
      by_cases hj : j = 0
      · subst hj
        have hi : i ≠ 2 := fun hi => h ⟨hi, rfl⟩
        simp [hi]
      · simp [hj]

/-! ## Transfer images (no symmetry hypothesis) -/

theorem swapJ_entry (i j : Fin 4) : swapJ (entry i j) = entryBar j i := by
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [entry, entryBar, conjTranspose_apply, single_apply, and_comm]

theorem bimodL_aJ_entry (j : Fin 4) : bimodLCCM aJ (entry 0 j) = (-1 : ℂ) • entry 1 j := by
  refine Prod.ext ?_ ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [aJ, bimodLCCM, L, quatM2_jQuat, qJ, weakMat, colourMat, entry, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, single_apply]

theorem bimodR_colour_entry (i : Fin 4) (a b : Fin 3) :
    bimodRCCM (0, 0, single a b 1) (entry i a.succ) = entry i b.succ := by
  refine Prod.ext ?_ ?_
  · simp only [bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, piColour_apply, entry]
    ext r s
    fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
      simp [colourMat, Matrix.mul_apply, Fin.sum_univ_four, single_apply]
  · simp [bimodRCCM, R_op, entry, weakMat_zero]

/-- A representative entry of each node. -/
def repRow : Fin 6 → Fin 4 := ![0, 0, 2, 3, 2, 3]
def repCol : Fin 6 → Fin 4 := ![0, 1, 0, 0, 1, 1]

theorem node_rep (k : Fin 6) : node (repRow k) (repCol k) = k := by fin_cases k <;> rfl

/-- The coefficient of `U` on node `k`. -/
noncomputable def coeffU (U : HFGen →ₗ[ℝ] HFGen) (k : Fin 6) : ℂ := (U (entry (repRow k) (repCol k))).1 (repRow k) (repCol k)

section Comm
variable {U : HFGen →ₗ[ℝ] HFGen} (hU : IsTripleSym U)
include hU

theorem comm_prRc (k : Fin 3) (p : HFGen) : U (prRc k p) = prRc k (U p) :=
  commR_apply hU.cLinear hU.commR _ p

theorem comm_rowP (i : Fin 4) (p : HFGen) : U (rowP i p) = rowP i (U p) := by
  fin_cases i
  · exact comm_prL0 hU.cLinear hU.commL p
  · exact comm_prL1 hU.cLinear hU.commL p
  · exact comm_prL2 hU.cLinear hU.commL p
  · exact comm_prL3 hU.cLinear hU.commL p

theorem comm_colP (j : Fin 4) (p : HFGen) : U (colP j p) = colP j (U p) := by
  unfold colP
  split_ifs with h
  · exact comm_prRlep hU.cLinear hU.commR p
  · exact comm_prRc hU _ p

theorem comm_projP (i j : Fin 4) (p : HFGen) : U (projP i j p) = projP i j (U p) := by
  unfold projP
  split_ifs
  · rw [comm_prGm hU.cLinear hU.commGamma, comm_prRlep hU.cLinear hU.commR, comm_prL2 hU.cLinear hU.commL]
  · rw [comm_colP hU, comm_rowP hU]

/-! ## B4, B6. Lines -/

theorem lineP (i j : Fin 4) : U (entry i j) = (U (entry i j)).1 i j • entry i j :=
  line_of (comm_projP hU i j) (projP_eq i j) (by simp [entry])

/-- `J` gives the antiparticle lines, with conjugate coefficients. -/
theorem lineA (i j : Fin 4) : U (entryBar j i) = star ((U (entry i j)).1 i j) • entryBar j i := by
  have h := LinearMap.congr_fun hU.commJ (entry i j)
  simp only [Module.End.mul_apply] at h
  rw [swapJ_entry] at h
  rw [h]
  conv_lhs => rw [lineP hU i j]
  rw [swapJ_smul, swapJ_entry]

theorem coeff_norm (i j : Fin 4) : ‖(U (entry i j)).1 i j‖ = 1 :=
  norm_one_of_line (fun p => hU.isometry p p) (lineP hU i j) (frobPairGen_single1 i j)

/-! ## B5. Coefficients are constant on nodes -/

/-- The doublet transfer: `π(j)` maps `↑L` to `−↓L`, so the two rows share a coefficient. -/
theorem coeff_doublet (j : Fin 4) : (U (entry 1 j)).1 1 j = (U (entry 0 j)).1 0 j := by
  have k := commL_apply hU.cLinear hU.commL aJ (entry 0 j)
  rw [bimodL_aJ_entry, cLinear_smul hU.cLinear, lineP hU 1 j, lineP hU 0 j, bimodL_smul, bimodL_aJ_entry] at k
  have e := congrArg (fun p : HFGen => p.1 1 j) k
  simp [entry, single_apply] at e
  exact e

/-- The colour transfer: `π°(0, 0, E_ab)` moves colour `a` to colour `b`. -/
theorem coeff_colour (i : Fin 4) (a b : Fin 3) : (U (entry i b.succ)).1 i b.succ = (U (entry i a.succ)).1 i a.succ := by
  have k := commR_apply hU.cLinear hU.commR (0, 0, single a b 1) (entry i a.succ)
  rw [bimodR_colour_entry, lineP hU i b.succ, lineP hU i a.succ, bimodR_smul, bimodR_colour_entry] at k
  have e := congrArg (fun p : HFGen => p.1 i b.succ) k
  simp [entry, single_apply] at e
  exact e

theorem coeff_eq_node (i j : Fin 4) : (U (entry i j)).1 i j = coeffU U (node i j) := by
  have d := coeff_doublet hU
  have col : ∀ (r : Fin 4) (k : Fin 3), (U (entry r k.succ)).1 r k.succ = (U (entry r 1)).1 r 1 :=
    fun r k => coeff_colour hU r 0 k
  fin_cases i <;> fin_cases j
  · rfl
  · exact col 0 0
  · exact col 0 1
  · exact col 0 2
  · exact d 0
  · exact (d 1).trans (col 0 0)
  · exact (d 2).trans (col 0 1)
  · exact (d 3).trans (col 0 2)
  · rfl
  · exact col 2 0
  · exact col 2 1
  · exact col 2 2
  · rfl
  · exact col 3 0
  · exact col 3 1
  · exact col 3 2

end Comm

/-! ## B7. N1 -/

/-- ★★ **N1.** Every symmetry of the triple is a node phase. -/
theorem isTripleSym_iff (U : HFGen →ₗ[ℝ] HFGen) : IsTripleSym U ↔ ∃ u, IsUnitPhase u ∧ U = nodePhase u := by
  refine ⟨fun hU => ⟨coeffU U, fun k => ?_, ?_⟩, fun ⟨u, hu, h⟩ => h ▸ isTripleSym_nodePhase hu⟩
  · have hn := coeff_norm hU (repRow k) (repCol k)
    rw [Complex.star_def, Complex.conj_mul', show coeffU U k = (U (entry (repRow k) (repCol k))).1 (repRow k) (repCol k)
      from rfl, hn]; simp
  · refine LinearMap.ext fun p => ?_
    conv_lhs => rw [sum_entries p]
    have hl : ∀ i j, U (p.1 i j • entry i j) = (p.1 i j * coeffU U (node i j)) • entry i j := by
      intro i j
      rw [cLinear_smul hU.cLinear, lineP hU, coeff_eq_node hU, smul_smul]
    have ha : ∀ a b, U (p.2 a b • entryBar a b) = (p.2 a b * star (coeffU U (node b a))) • entryBar a b := by
      intro a b
      rw [cLinear_smul hU.cLinear, lineA hU b a, coeff_eq_node hU, smul_smul]
    simp only [map_add, map_sum, hl, ha]
    obtain ⟨x, y⟩ := p
    refine Prod.ext ?_ ?_ <;> ext r s <;>
      simp [entry, entryBar, Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, single_apply, Finset.sum_ite_eq',
        Finset.sum_ite_eq, ite_and, hadamard_apply, phaseMat, conjTranspose_apply, mul_comm]

theorem isUnitPhase_coeffU {U : HFGen →ₗ[ℝ] HFGen} (hU : IsTripleSym U) : IsUnitPhase (coeffU U) := fun k => by
  have hn := coeff_norm hU (repRow k) (repCol k)
  rw [Complex.star_def, Complex.conj_mul']
  simp only [coeffU] at hn ⊢
  rw [hn]; simp

/-! ## B8. N2: the symmetry group is a 6-torus -/

theorem nodePhase_entry (u : Fin 6 → ℂ) (i j : Fin 4) : nodePhase u (entry i j) = u (node i j) • entry i j := by
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [entry, hadamard_apply, phaseMat, single_apply] <;>
    split_ifs <;> simp_all

theorem coeffU_nodePhase (u : Fin 6 → ℂ) : coeffU (nodePhase u) = u := by
  funext k; rw [coeffU, nodePhase_entry, node_rep]; simp [entry]

theorem eq_nodePhase_coeffU {U : HFGen →ₗ[ℝ] HFGen} (hU : IsTripleSym U) : U = nodePhase (coeffU U) := by
  obtain ⟨u, hu, rfl⟩ := (isTripleSym_iff U).1 hU
  rw [coeffU_nodePhase]

/-- ★ **N2.** `nodePhase` is injective. -/
theorem nodePhase_injective {u v : Fin 6 → ℂ} (h : nodePhase u = nodePhase v) : u = v := by
  rw [← coeffU_nodePhase u, ← coeffU_nodePhase v, h]

theorem nodePhase_mul (u v : Fin 6 → ℂ) : nodePhase u * nodePhase v = nodePhase (u * v) :=
  LinearMap.ext fun p => nodePhase_comp u v p

theorem nodePhase_one' : nodePhase 1 = 1 := LinearMap.ext fun p => nodePhase_one p

theorem isUnitPhase_one : IsUnitPhase 1 := fun k => by simp

/-- The symmetries of the triple, as a subgroup of `GL_ℝ(H_F)`. -/
noncomputable def TripleSymGroup : Subgroup (Module.End ℝ HFGen)ˣ where
  carrier := {U | IsTripleSym (U : Module.End ℝ HFGen)}
  mul_mem' {U V} hU hV := by
    simp only [Set.mem_setOf_eq, Units.val_mul] at hU hV ⊢
    rw [eq_nodePhase_coeffU hU, eq_nodePhase_coeffU hV, nodePhase_mul]
    exact isTripleSym_nodePhase ((isUnitPhase_coeffU hU).mul (isUnitPhase_coeffU hV))
  one_mem' := by
    simp only [Set.mem_setOf_eq, Units.val_one]
    rw [← nodePhase_one']; exact isTripleSym_nodePhase isUnitPhase_one
  inv_mem' {U} hU := by
    simp only [Set.mem_setOf_eq] at hU ⊢
    have hu := isUnitPhase_coeffU hU
    have : ((U⁻¹ : (Module.End ℝ HFGen)ˣ) : Module.End ℝ HFGen) = nodePhase (star (coeffU (U : Module.End ℝ HFGen))) := by
      apply Units.inv_eq_of_mul_eq_one_right
      have key : nodePhase (coeffU (U : Module.End ℝ HFGen)) * nodePhase (star (coeffU (U : Module.End ℝ HFGen))) = 1 := by
        rw [nodePhase_mul, mul_star_eq_one hu, nodePhase_one']
      exact (congrArg (· * nodePhase (star (coeffU (U : Module.End ℝ HFGen)))) (eq_nodePhase_coeffU hU)).trans key
    rw [this]; exact isTripleSym_nodePhase hu.conj

theorem mem_tripleSymGroup (U : (Module.End ℝ HFGen)ˣ) : U ∈ TripleSymGroup ↔ IsTripleSym (U : Module.End ℝ HFGen) :=
  Iff.rfl

/-- `nodePhase u` as a unit. -/
noncomputable def nodePhaseUnit (u : Fin 6 → ℂ) (hu : IsUnitPhase u) : (Module.End ℝ HFGen)ˣ :=
  ⟨nodePhase u, nodePhase (star u), by rw [nodePhase_mul, mul_star_eq_one hu, nodePhase_one'],
    by rw [nodePhase_mul, star_mul_eq_one hu, nodePhase_one']⟩

theorem coeffU_mul {U V : HFGen →ₗ[ℝ] HFGen} (hU : IsTripleSym U) (hV : IsTripleSym V) :
    coeffU (U * V) = coeffU U * coeffU V := by
  rw [eq_nodePhase_coeffU hU, eq_nodePhase_coeffU hV, nodePhase_mul, coeffU_nodePhase, coeffU_nodePhase,
    coeffU_nodePhase]

/-- The phases of a symmetry, on the circle. -/
noncomputable def tripleSymHom : TripleSymGroup →* (Fin 6 → Circle) where
  toFun U k := circOf (coeffU ((U : (Module.End ℝ HFGen)ˣ) : Module.End ℝ HFGen) k)
    (coeff_norm U.2 (repRow k) (repCol k))
  map_one' := by
    funext k; apply Circle.ext
    simp only [OneMemClass.coe_one, Units.val_one, circOf_coe, Pi.one_apply, Circle.coe_one]
    rw [← nodePhase_one', coeffU_nodePhase]; rfl
  map_mul' U V := by
    funext k; apply Circle.ext
    simp only [Subgroup.coe_mul, Units.val_mul, circOf_coe, Pi.mul_apply, Circle.coe_mul]
    rw [coeffU_mul U.2 V.2]; rfl

/-- ★ **N2.** The symmetry group of the triple is a 6-torus. -/
noncomputable def tripleSymEquiv : TripleSymGroup ≃* (Fin 6 → Circle) :=
  MulEquiv.ofBijective tripleSymHom ⟨by
    intro U V h
    have hc : coeffU ((U : (Module.End ℝ HFGen)ˣ) : Module.End ℝ HFGen) =
        coeffU ((V : (Module.End ℝ HFGen)ˣ) : Module.End ℝ HFGen) := by
      funext k; have := congrArg (fun f => ((f k : Circle) : ℂ)) h; simpa [tripleSymHom] using this
    apply Subtype.ext; apply Units.ext
    rw [eq_nodePhase_coeffU U.2, eq_nodePhase_coeffU V.2, hc],
  by
    intro g
    have hu : IsUnitPhase fun k => (g k : ℂ) := fun k => circle_star_mul (g k)
    refine ⟨⟨nodePhaseUnit _ hu, isTripleSym_nodePhase hu⟩, ?_⟩
    funext k; apply Circle.ext
    simp only [tripleSymHom, MonoidHom.coe_mk, OneHom.coe_mk, circOf_coe]
    show coeffU (nodePhase fun k => (g k : ℂ)) k = (g k : ℂ)
    rw [coeffU_nodePhase]⟩

/-! ## B9. N3: the full stabiliser -/

/-- ★ **N3.** A symmetry fixes `D(Y)` iff it is a node phase fixing `Y`. -/
theorem tripleStab_iff (Y : Yukawa) (U : HFGen →ₗ[ℝ] HFGen) :
    IsTripleSym U ∧ U * diracY Y = diracY Y * U ↔ ∃ u, IsUnitPhase u ∧ U = nodePhase u ∧ rotY u Y = Y := by
  constructor
  · rintro ⟨hU, hc⟩
    obtain ⟨u, hu, rfl⟩ := (isTripleSym_iff U).1 hU
    refine ⟨u, hu, rfl, diracY_injective ?_⟩
    rw [nodePhase_diracY hu] at hc
    refine LinearMap.ext fun p => ?_
    have := LinearMap.congr_fun hc (nodePhase (star u) p)
    simp only [Module.End.mul_apply, nodePhase_nodePhase_star hu] at this
    exact this
  · rintro ⟨u, hu, rfl, hr⟩
    exact ⟨isTripleSym_nodePhase hu, by rw [nodePhase_diracY hu, hr]⟩

/-- The symmetries fixing `D(Y)`. -/
noncomputable def TripleStab (Y : Yukawa) : Subgroup TripleSymGroup where
  carrier := {U | Commute (((U : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) (diracY Y)}
  mul_mem' {U V} hU hV := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Units.val_mul] at hU hV ⊢
    exact hU.mul_left hV
  one_mem' := by simp
  inv_mem' {U} hU := by
    simp only [Set.mem_setOf_eq, InvMemClass.coe_inv] at hU ⊢
    exact hU.units_inv_left

/-- The sign of a lepton phase. -/
noncomputable def signOf (z : ℂ) : ℤˣ := if z = 1 then 1 else -1

theorem signOf_mul {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : signOf (a * b) = signOf a * signOf b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [signOf] <;> norm_num

theorem signOf_inj {a b : ℂ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (h : signOf a = signOf b) : a = b := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · simp [signOf, hne] at h
  · simp [signOf, hne] at h
  · rfl

theorem stab_coeffs {Y : Yukawa} (hY : IsGeneric Y) (U : TripleStab Y) :
    let u := coeffU ((((U : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen)
    (u 2 = 1 ∨ u 2 = -1) ∧ u 0 = u 2 ∧ u 3 = u 2 ∧ u 4 = u 1 ∧ u 5 = u 1 := by
  intro u
  have hS := (U : TripleSymGroup).2
  rw [mem_tripleSymGroup] at hS
  have hc : _ * diracY Y = diracY Y * _ := U.2
  obtain ⟨v, hv, hUv, hr⟩ := (tripleStab_iff Y _).1 ⟨hS, hc⟩
  have : u = v := by simp only [u]; rw [hUv, coeffU_nodePhase]
  rw [this]
  exact (rotY_eq_self_iff hv hY).1 hr

/-- `U ↦ (w, s)` on the stabiliser of a generic `D(Y)`. -/
noncomputable def tripleStabHom {Y : Yukawa} (hY : IsGeneric Y) : TripleStab Y →* Circle × ℤˣ where
  toFun U := (tripleSymHom (U : TripleSymGroup) 1,
    signOf (coeffU ((((U : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) 2))
  map_one' := by
    refine Prod.ext (by simp) ?_
    simp only [OneMemClass.coe_one, Units.val_one]
    rw [← nodePhase_one', coeffU_nodePhase]; simp [signOf]
  map_mul' U V := by
    refine Prod.ext (by simp) ?_
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [coeffU_mul (U : TripleSymGroup).2 (V : TripleSymGroup).2, Pi.mul_apply]
    exact signOf_mul (stab_coeffs hY U).1 (stab_coeffs hY V).1

/-- ★ **N3.** For generic `Y`, the stabiliser of `D(Y)` among the symmetries is `U(1) × ℤ/2`. -/
noncomputable def tripleStabEquiv {Y : Yukawa} (hY : IsGeneric Y) : TripleStab Y ≃* Circle × ℤˣ :=
  MulEquiv.ofBijective (tripleStabHom hY) ⟨by
    intro U V h
    have h1 : coeffU ((((U : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) 1 =
        coeffU ((((V : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) 1 := by
      have := congrArg (fun z => ((z.1 : Circle) : ℂ)) h; simpa [tripleStabHom, tripleSymHom] using this
    have h2 : coeffU ((((U : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) 2 =
        coeffU ((((V : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) 2 := by
      have := congrArg (fun z => z.2) h
      simp only [tripleStabHom, MonoidHom.coe_mk, OneHom.coe_mk] at this
      exact signOf_inj (stab_coeffs hY U).1 (stab_coeffs hY V).1 this
    obtain ⟨-, a0, a3, a4, a5⟩ := stab_coeffs hY U
    obtain ⟨-, b0, b3, b4, b5⟩ := stab_coeffs hY V
    have hc : coeffU ((((U : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) =
        coeffU ((((V : TripleSymGroup) : (Module.End ℝ HFGen)ˣ)) : Module.End ℝ HFGen) := by
      funext k; fin_cases k
      · exact a0.trans (h2.trans b0.symm)
      · exact h1
      · exact h2
      · exact a3.trans (h2.trans b3.symm)
      · exact a4.trans (h1.trans b4.symm)
      · exact a5.trans (h1.trans b5.symm)
    apply Subtype.ext; apply Subtype.ext; apply Units.ext
    rw [eq_nodePhase_coeffU (U : TripleSymGroup).2, eq_nodePhase_coeffU (V : TripleSymGroup).2, hc],
  by
    rintro ⟨w, ε⟩
    set s : ℂ := ((ε : ℤ) : ℂ)
    have hs : s = 1 ∨ s = -1 := by
      rcases Int.units_eq_one_or ε with h | h <;> simp [s, h]
    set u : Fin 6 → ℂ := ![s, (w : ℂ), s, s, (w : ℂ), (w : ℂ)]
    have hu : IsUnitPhase u := by
      intro k
      have hw := circle_star_mul w
      have hss : star s * s = 1 := by rcases hs with h | h <;> rw [h] <;> simp
      have hss' : (starRingEnd ℂ) s * s = 1 := hss
      have hw' : (starRingEnd ℂ) (w : ℂ) * (w : ℂ) = 1 := hw
      fin_cases k <;> simp [u, hw', hss']
    have hr : rotY u Y = Y := (rotY_eq_self_iff hu hY).2 ⟨hs, rfl, rfl, rfl, rfl⟩
    have hmem : nodePhaseUnit u hu ∈ TripleSymGroup := isTripleSym_nodePhase hu
    have hstab : (⟨nodePhaseUnit u hu, hmem⟩ : TripleSymGroup) ∈ TripleStab Y := by
      show Commute (nodePhase u) (diracY Y)
      exact ((tripleStab_iff Y _).2 ⟨u, hu, rfl, hr⟩).2
    refine ⟨⟨_, hstab⟩, ?_⟩
    refine Prod.ext (Circle.ext ?_) ?_
    · show coeffU (nodePhase u) 1 = (w : ℂ)
      rw [coeffU_nodePhase]; rfl
    · show signOf (coeffU (nodePhase u) 2) = ε
      rw [coeffU_nodePhase]
      rcases Int.units_eq_one_or ε with h | h <;> simp [u, s, h, signOf] <;> norm_num⟩

/-! ## B10. N4: `Γm` is load-bearing, and only at `ν_R` -/

/-- The `ν_R` swap: `x₂₀ ↔ y₀₂`, identity elsewhere. -/
noncomputable def nuRSwap : HFGen →ₗ[ℝ] HFGen where
  toFun p := p + (p.2 0 2 - p.1 2 0) • vNuR + (p.1 2 0 - p.2 0 2) • wNuRbar
  map_add' p q := by
    refine Prod.ext ?_ ?_ <;> ext a b <;> simp [vNuR, wNuRbar, single_apply] <;> split_ifs <;> ring
  map_smul' r p := by
    refine Prod.ext ?_ ?_ <;> ext a b <;> simp [vNuR, wNuRbar, single_apply] <;> split_ifs <;> ring

theorem nuRSwap_apply (p : HFGen) :
    nuRSwap p = p + (p.2 0 2 - p.1 2 0) • vNuR + (p.1 2 0 - p.2 0 2) • wNuRbar := rfl

theorem nuRSwap_vNuR : nuRSwap vNuR = wNuRbar := by
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [nuRSwap_apply, vNuR, wNuRbar, single_apply] <;>
    split_ifs <;> simp_all

theorem nuRSwap_nuRSwap (p : HFGen) : nuRSwap (nuRSwap p) = p := by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext a b <;> simp [nuRSwap_apply, vNuR, wNuRbar, single_apply] <;>
    split_ifs <;> simp_all

theorem bimodL_entries (a : AFinite) (p : HFGen) :
    (bimodLCCM a p).1 2 0 = a.1 * p.1 2 0 ∧ (bimodLCCM a p).2 0 2 = a.1 * p.2 0 2 := by
  constructor <;> simp [bimodLCCM, L, weakMat, colourMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_four]

theorem bimodR_entries (b : AFinite) (p : HFGen) :
    (bimodRCCM b p).1 2 0 = b.1 * p.1 2 0 ∧ (bimodRCCM b p).2 0 2 = b.1 * p.2 0 2 := by
  constructor <;> simp [bimodRCCM, R_op, weakMat, colourMat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `[VW]` ★ **N4.** The `ν_R` swap satisfies every condition but `Γm`, and it is not a node phase. -/
theorem nuRSwap_witness :
    IsCLinearGen nuRSwap ∧ (∀ p q, frobPairGen (nuRSwap p) (nuRSwap q) = frobPairGen p q) ∧
    Function.Bijective nuRSwap ∧ (∀ a, nuRSwap * bimodLCCM a = bimodLCCM a * nuRSwap) ∧
    (∀ b, nuRSwap * bimodRCCM b = bimodRCCM b * nuRSwap) ∧ nuRSwap * swapJ = swapJ * nuRSwap ∧
    nuRSwap * gammaMixGen ≠ gammaMixGen * nuRSwap ∧ ∀ u, nuRSwap ≠ nodePhase u := by
  refine ⟨fun p => ?_, fun p q => ?_, ⟨fun p q h => ?_, fun p => ⟨nuRSwap p, nuRSwap_nuRSwap p⟩⟩,
    fun a => ?_, fun b => ?_, ?_, ?_, fun u h => ?_⟩
  · obtain ⟨x, y⟩ := p
    refine Prod.ext ?_ ?_ <;> ext r s <;> simp [nuRSwap_apply, vNuR, wNuRbar, single_apply] <;> split_ifs <;>
      simp_all <;> ring
  · obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    simp only [frobPairGen, frobPair, nuRSwap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      conjTranspose_apply, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Matrix.add_apply, Matrix.smul_apply, vNuR, wNuRbar, single_apply]
    simp
    ring
  · rw [← nuRSwap_nuRSwap p, h, nuRSwap_nuRSwap]
  · refine LinearMap.ext fun p => ?_
    obtain ⟨e1, e2⟩ := bimodL_entries a p
    simp only [Module.End.mul_apply, nuRSwap_apply, map_add, bimodL_smul, bimodL_vNuR, bimodL_wNuRbar, e1, e2,
      smul_smul]
    module
  · refine LinearMap.ext fun p => ?_
    obtain ⟨e1, e2⟩ := bimodR_entries b p
    simp only [Module.End.mul_apply, nuRSwap_apply, map_add, bimodR_smul, bimodR_vNuR, bimodR_wNuRbar, e1, e2,
      smul_smul]
    module
  · refine LinearMap.ext fun p => ?_
    obtain ⟨x, y⟩ := p
    refine Prod.ext ?_ ?_ <;> ext r s <;>
      simp [Module.End.mul_apply, nuRSwap_apply, vNuR, wNuRbar, single_apply, conjTranspose_apply] <;>
      split_ifs <;> simp_all
  · intro h
    have k := LinearMap.congr_fun h vNuR
    rw [Module.End.mul_apply, Module.End.mul_apply, gammaMixGen_vNuR, nuRSwap_vNuR] at k
    have e := congrArg (fun p : HFGen => p.2 0 2) k
    simp [nuRSwap_apply, vNuR, wNuRbar, gammaMixGen, R_op, chiralityMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      single_apply] at e
    norm_num at e
  · have k := LinearMap.congr_fun h vNuR
    rw [nuRSwap_vNuR] at k
    have e := congrArg (fun p : HFGen => p.2 0 2) k
    simp [vNuR, wNuRbar, hadamard_apply, single_apply] at e

/-- **N5** (by citation): `isoSwap` satisfies every condition except commuting with `π` (`moduli_need_algebra`), so it
is not a node phase: every node phase commutes with `π`. -/
theorem isoSwap_not_nodePhase : ∀ u, isoSwap ≠ nodePhase u := by
  intro u h
  apply isoSwap_not_comm_bimodL
  rw [h]
  exact nodePhase_bimodLCCM u aI

end Compatibility.NCG
