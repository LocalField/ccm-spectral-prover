import CCM.NCG.Moduli
import CCM.NCG.KOPairing
import CCM.NCG.Classification.Main

/-!
# The Krajewski diagram of the Chamseddine–Connes–Marcolli finite geometry `F`, one generation

A Krajewski diagram records a real finite spectral triple combinatorially:
* **nodes** are the irreducible `A ⊗ A°` blocks of `H` (here twelve, each of multiplicity one), each carrying a grading
  sign and a `J`-partner;
* **edges** are the blocks where the Dirac operator may be nonzero.

This file builds the diagram of `F` on ccm's carrier (`HFGen = M₄(ℂ) × M₄(ℂ)`) from the operators themselves.
* **§1 Nodes.** `nodeP k` (particle node `k`) and `nodePbar k` (its antiparticle), with `k = 0` lepton-L,
  `1` quark-L, `2` `ν_R`, `3` `e_R`, `4` `u_R`, `5` `d_R`. They sum to the identity (`sum_nodes`), and the moduli file's
  phase symmetry is a scalar on each (`nodePhase_eq_sum`).
* **§2 Labels.** The grading `Γm` is `+1` on left-handed particle nodes and `−1` on right-handed ones, and the opposite
  on antiparticle nodes (`gammaMixGen_nodeP`, `gammaMixGen_nodePbar`: KO-dimension 6, `J` anticommutes with `Γm`).
  `J` exchanges each node with its partner (`swapJ_nodeP`). On node `k`, `π(a)` sees only the summand `leftS k` of
  `a` and `π°(b)` only the summand `rightS k` of `b` (`bimodL_nodeP`, `bimodR_nodeP`).
* **§3 The signed multiplicity matrix** `krajMult` (summands `ℂ, ℍ, M₃(ℂ)`): the signed count of nodes with left
  summand `ℓ` and right summand `r`. It is antisymmetric (KO 6) and equals `[[0,−1,−2],[1,0,1],[2,−1,0]]`.
  ★ `pairMat_eq_weighted`: the K₀ intersection form `pairMat` (`KOPairing`, CCM 2006 Prop 2.29: the
  operator pairing on the generators `e₁, e₂, f₃`) is `W · krajMult · W` with `W = diag(1, 2, 1)`. The `2` is the
  complex rank of `e₂ = 1_ℍ` on its irreducible module `ℂ²`. `krajMult_ne_pairMat`: they are **not** equal, so
  "the signed multiplicity matrix is `pairMat`" is false as a bare statement.
* **§4 Edges.** `diracY_nodeP_*`: `D(Y)` maps each particle node into its neighbours only:
  lepton-L ↔ `ν_R` (`Y_ν`), lepton-L ↔ `e_R` (`Y_e`), quark-L ↔ `u_R` (`Y_u`), quark-L ↔ `d_R` (`Y_d`), and
  `ν_R` ↔ `ν̄_R` (`Y_R`, the only particle–antiparticle edge). Antiparticle edges are the `J`-mirrors
  (`diracY_nodePbar`). By the classification (`isCCMDirac_iff`), every Chamseddine–Connes–Marcolli Dirac operator
  on the carrier is supported on these edges (`edges_of_isCCMDirac`).

With `Moduli.lean`: the diagram has five edges, each carrying one complex weight, and the moduli are their five
absolute values.
-/

namespace Compatibility.NCG

open Matrix KOPairing

/-! ## §1  Nodes -/

/-- The `0/1` mask of particle node `k`. -/
noncomputable def nodeMask (k : Fin 6) : HFBlock := phaseMat (Pi.single k 1)

theorem nodeMask_apply (k : Fin 6) (i j : Fin 4) : nodeMask k i j = if node i j = k then 1 else 0 := by
  simp [nodeMask, phaseMat, Pi.single_apply]

/-- Particle node `k`: the projection onto the entries of `x` in that node. -/
noncomputable def nodeP (k : Fin 6) : HFGen →ₗ[ℝ] HFGen := prodEnd (hadL (nodeMask k)) 0

/-- Antiparticle node `k̄`: the projection onto the entries of `y` in the transposed node. -/
noncomputable def nodePbar (k : Fin 6) : HFGen →ₗ[ℝ] HFGen := prodEnd 0 (hadL (nodeMask k)ᴴ)

@[simp] theorem nodeP_apply (k : Fin 6) (p : HFGen) : nodeP k p = (nodeMask k ⊙ p.1, 0) := rfl
@[simp] theorem nodePbar_apply (k : Fin 6) (p : HFGen) : nodePbar k p = (0, (nodeMask k)ᴴ ⊙ p.2) := rfl

theorem sum_nodeMask (i j : Fin 4) : ∑ k, nodeMask k i j = 1 := by
  simp [nodeMask_apply, Finset.sum_ite_eq]

/-- The twelve nodes exhaust the carrier. -/
theorem sum_nodes (p : HFGen) : ∑ k, (nodeP k p + nodePbar k p) = p := by
  obtain ⟨x, y⟩ := p
  rw [Finset.sum_add_distrib]
  refine Prod.ext ?_ ?_ <;> ext i j
  · simp only [Prod.fst_add, Prod.fst_sum, nodeP_apply, nodePbar_apply, Matrix.add_apply, Matrix.sum_apply,
      hadamard_apply, Matrix.zero_apply, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, sum_nodeMask, one_mul]
  · simp only [Prod.snd_add, Prod.snd_sum, nodeP_apply, nodePbar_apply, Matrix.add_apply, Matrix.sum_apply,
      hadamard_apply, Matrix.zero_apply, Finset.sum_const_zero, zero_add, ← Finset.sum_mul, conjTranspose_apply]
    have : ∑ k, star (nodeMask k j i) = 1 := by rw [← star_sum, sum_nodeMask, star_one]
    rw [this, one_mul]

/-- The phase symmetry of `Moduli.lean` is the scalar `u k` on particle node `k` and `ū k` on its partner. -/
theorem nodePhase_eq_sum (u : Fin 6 → ℂ) (p : HFGen) :
    nodePhase u p = ∑ k, (u k • nodeP k p + star (u k) • nodePbar k p) := by
  obtain ⟨x, y⟩ := p
  rw [Finset.sum_add_distrib]
  refine Prod.ext ?_ ?_ <;> ext i j
  · simp [Matrix.sum_apply, hadamard_apply, nodeMask_apply, phaseMat, Prod.fst_sum, Finset.sum_ite_eq']
  · simp [Matrix.sum_apply, hadamard_apply, nodeMask_apply, phaseMat, Prod.snd_sum, conjTranspose_apply,
      Finset.sum_ite_eq', apply_ite star]

theorem hadamard_nodeMask_apply' (k : Fin 6) (x : HFBlock) (i j : Fin 4) :
    (nodeMask k ⊙ x) i j = if node i j = k then x i j else 0 := by
  rw [hadamard_apply, nodeMask_apply]; split_ifs <;> simp

/-! ## §2  Labels: grading, `J`-partner, summands -/

/-- Grading sign of particle node `k`: left-handed `+1`, right-handed `−1`. -/
def sgn : Fin 6 → ℤ := ![1, 1, -1, -1, -1, -1]

theorem hadamard_nodeMaskH_apply (k : Fin 6) (y : HFBlock) (i j : Fin 4) :
    ((nodeMask k)ᴴ ⊙ y) i j = if node j i = k then y i j else 0 := by
  rw [hadamard_apply, conjTranspose_apply, nodeMask_apply]; split_ifs <;> simp

theorem chi_nodeMask (k : Fin 6) (x : HFBlock) :
    chiralityMatrix * (nodeMask k ⊙ x) = (sgn k : ℂ) • (nodeMask k ⊙ x) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMask_apply', Matrix.smul_apply, smul_eq_mul]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, sgn, node]

theorem nodeMaskH_chi (k : Fin 6) (y : HFBlock) :
    ((nodeMask k)ᴴ ⊙ y) * (-chiralityMatrix) = (-(sgn k : ℂ)) • ((nodeMask k)ᴴ ⊙ y) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMaskH_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.neg_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [chiralityMatrix, sgn, node]

theorem gammaMixGen_nodeP (k : Fin 6) (p : HFGen) : gammaMixGen (nodeP k p) = (sgn k : ℂ) • nodeP k p := by
  refine Prod.ext ?_ ?_
  · simp [gammaMixGen, gammaF, L, chi_nodeMask]
  · simp [gammaMixGen, R_op]

theorem gammaMixGen_nodePbar (k : Fin 6) (p : HFGen) :
    gammaMixGen (nodePbar k p) = (-(sgn k : ℂ)) • nodePbar k p := by
  refine Prod.ext ?_ ?_
  · simp [gammaMixGen, gammaF, L]
  · simp only [gammaMixGen, prodEnd_apply, R_op, LinearMap.mulRight_apply, nodePbar_apply, Prod.smul_snd]
    exact nodeMaskH_chi k p.2

/-- `J` maps particle node `k` onto antiparticle node `k̄`. -/
theorem swapJ_nodeP (k : Fin 6) (p : HFGen) : swapJ (nodeP k p) = nodePbar k (swapJ p) := by
  obtain ⟨x, y⟩ := p
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp [hadamard_apply, conjTranspose_apply, nodeMask_apply, apply_ite star]

/-- The summand of `A_F = ℂ ⊕ ℍ ⊕ M₃(ℂ)` (`0`, `1`, `2`) acting on the left of particle node `k`. -/
def leftS : Fin 6 → Fin 3 := ![1, 1, 0, 0, 0, 0]
/-- The summand acting on the right of particle node `k`. -/
def rightS : Fin 6 → Fin 3 := ![0, 2, 0, 0, 2, 2]

/-- The component of `a` in summand `s`. -/
def sel (s : Fin 3) (a : AFinite) : AFinite :=
  if s = 0 then (a.1, 0, 0) else if s = 1 then (0, a.2.1, 0) else (0, 0, a.2.2)

/-- Row blocks: the weak matrix acts on node `k`'s rows through its quaternion part (`k = 0, 1`) or its `λ`
part (`k = 2, …, 5`). -/
theorem weakMat_nodeMask (k : Fin 6) (l : ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ) (x : HFBlock) :
    weakMat l q * (nodeMask k ⊙ x) =
      (if leftS k = 1 then weakMat 0 q else weakMat l 0) * (nodeMask k ⊙ x) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMask_apply']
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [leftS, weakMat, node]

/-- Column blocks: the colour matrix acts on node `k`'s columns through `λ` (lepton nodes) or `m` (quark nodes). -/
theorem nodeMask_colourMat (k : Fin 6) (l : ℂ) (m : Matrix (Fin 3) (Fin 3) ℂ) (x : HFBlock) :
    (nodeMask k ⊙ x) * colourMat l m =
      (nodeMask k ⊙ x) * (if rightS k = 0 then colourMat l 0 else colourMat 0 m) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, hadamard_nodeMask_apply']
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [rightS, colourMat, node]

/-- On particle node `k`, `π(a)` depends only on the summand `leftS k` of `a`. -/
theorem bimodL_nodeP (k : Fin 6) (a : AFinite) (p : HFGen) :
    bimodLCCM a (nodeP k p) = bimodLCCM (sel (leftS k) a) (nodeP k p) := by
  refine Prod.ext ?_ ?_
  · simp only [bimodLCCM, prodEnd_apply, L, LinearMap.mulLeft_apply, piWeak_apply, nodeP_apply]
    rw [weakMat_nodeMask, weakMat_nodeMask k (sel (leftS k) a).1]
    fin_cases k <;> simp [leftS, sel]
  · simp [bimodLCCM, L]

/-- On particle node `k`, `π°(b)` depends only on the summand `rightS k` of `b`. -/
theorem bimodR_nodeP (k : Fin 6) (b : AFinite) (p : HFGen) :
    bimodRCCM b (nodeP k p) = bimodRCCM (sel (rightS k) b) (nodeP k p) := by
  refine Prod.ext ?_ ?_
  · simp only [bimodRCCM, prodEnd_apply, R_op, LinearMap.mulRight_apply, piColour_apply, nodeP_apply]
    rw [nodeMask_colourMat, nodeMask_colourMat k (sel (rightS k) b).1]
    fin_cases k <;> simp [rightS, sel]
  · simp [bimodRCCM, R_op]

/-! ## §3  The signed multiplicity matrix and the K₀ intersection form -/

/-- **Krajewski's signed multiplicity matrix** over the summands `ℂ, ℍ, M₃(ℂ)`: particle node `k` counts `sgn k`
at `(leftS k, rightS k)`; its `J`-partner counts `−sgn k` at the transposed place. -/
def krajMult : Matrix (Fin 3) (Fin 3) ℤ := fun l r =>
  ∑ k, ((if leftS k = l ∧ rightS k = r then sgn k else 0) + (if rightS k = l ∧ leftS k = r then -sgn k else 0))

theorem krajMult_eq : krajMult = !![0, -1, -2; 1, 0, 1; 2, -1, 0] := by
  ext l r; fin_cases l <;> fin_cases r <;> decide

theorem krajMult_antisymm : krajMult.transpose = -krajMult := by
  rw [krajMult_eq]; ext l r; fin_cases l <;> fin_cases r <;> rfl

/-- The weights: complex rank of each K₀ generator (`e₁ = 1_ℂ`, `e₂ = 1_ℍ`, `f₃` rank one in `M₃`) on its
irreducible module. -/
def krajWeight : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![1, 2, 1]

/-- ★ **The K₀ intersection form is the weighted signed multiplicity matrix.** -/
theorem pairMat_eq_weighted : pairMat = krajWeight * krajMult * krajWeight := by
  rw [krajMult_eq]; ext l r; fin_cases l <;> fin_cases r <;>
    simp [pairMat, krajWeight, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply]

/-- `[VW]` The bare identification fails: the weight `2` on `ℍ` is real. -/
theorem krajMult_ne_pairMat : krajMult ≠ pairMat := by
  rw [krajMult_eq]; intro h
  have := congrFun (congrFun h 1) 0
  simp [pairMat] at this

/-- The radical of `krajMult` is spanned by `W · (e₁ + e₂ − f₃) = (1, 2, −1)`. -/
theorem krajMult_radical : krajMult.mulVec ![1, 2, -1] = 0 := by
  rw [krajMult_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ## §4  Edges -/

theorem hadamard_nodeMask_apply (k : Fin 6) (x : HFBlock) (i j : Fin 4) :
    (nodeMask k ⊙ x) i j = if node i j = k then x i j else 0 := by
  rw [hadamard_apply, nodeMask_apply]; split_ifs <;> simp

/-- Lepton-L node: to `ν_R` with `Ȳ_ν`, to `e_R` with `Ȳ_e`. -/
theorem diracY_nodeP_0 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 0 p) = (star Y.nu • single 2 0 (p.1 0 0) + star Y.e • single 3 0 (p.1 1 0), 0) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- Quark-L node: to `u_R` with `Ȳ_u`, to `d_R` with `Ȳ_d`, colour by colour. -/
theorem diracY_nodeP_1 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 1 p) = (star Y.u • (single 2 1 (p.1 0 1) + single 2 2 (p.1 0 2) + single 2 3 (p.1 0 3)) +
      star Y.d • (single 3 1 (p.1 1 1) + single 3 2 (p.1 1 2) + single 3 3 (p.1 1 3)), 0) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- `ν_R` node: to lepton-L (`ν_L`) with `Y_ν` and to the antiparticle `ν̄_R` with `Ȳ_R`. -/
theorem diracY_nodeP_2 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 2 p) = (Y.nu • single 0 0 (p.1 2 0), star Y.R • single 0 2 (p.1 2 0)) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- `e_R` node: to lepton-L (`e_L`) with `Y_e`. -/
theorem diracY_nodeP_3 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 3 p) = (Y.e • single 1 0 (p.1 3 0), 0) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- `u_R` node: to quark-L (`u_L`) with `Y_u`, colour by colour. -/
theorem diracY_nodeP_4 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 4 p) = (Y.u • (single 0 1 (p.1 2 1) + single 0 2 (p.1 2 2) + single 0 3 (p.1 2 3)), 0) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- `d_R` node: to quark-L (`d_L`) with `Y_d`, colour by colour. -/
theorem diracY_nodeP_5 (Y : Yukawa) (p : HFGen) :
    diracY Y (nodeP 5 p) = (Y.d • (single 1 1 (p.1 3 1) + single 1 2 (p.1 3 2) + single 1 3 (p.1 3 3)), 0) := by
  obtain ⟨x, y⟩ := p
  simp only [nodeP_apply, diracY_apply, e02_eq_single, e00_eq_single, e20_eq_single, e13_eq_single,
    e31_eq_single, ePc_eq_single, mul_add, add_mul, single_mul_mul_single, one_mul, mul_one]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [single_apply, hadamard_nodeMask_apply, nodeMask_apply, node]

/-- Antiparticle edges are the `J`-mirrors of particle edges. -/
theorem diracY_nodePbar (Y : Yukawa) (k : Fin 6) (p : HFGen) :
    diracY Y (nodePbar k p) = swapJ (diracY Y (nodeP k (swapJ p))) := by
  have hJ := LinearMap.congr_fun (swapJ_diracY Y) (nodeP k (swapJ p))
  simp only [Module.End.mul_apply] at hJ
  rw [hJ, swapJ_nodeP]
  congr 2
  have := LinearMap.congr_fun swapJ_mul_swapJ p
  simpa using this

/-- ★ **Every Chamseddine–Connes–Marcolli Dirac operator on the carrier is supported on the diagram's edges**:
it is some `D(Y)` (classification), so on each node it acts by the edge formulas above. -/
theorem edges_of_isCCMDirac {D : HFGen →ₗ[ℝ] HFGen} (hD : IsCCMDirac D) : ∃ Y : Yukawa, D = diracY Y :=
  (isCCMDirac_iff D).mp hD

end Compatibility.NCG
