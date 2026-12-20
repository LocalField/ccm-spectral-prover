import CCM.NCG.OrderOneCCM
import CCM.NCG.DoubledKO

/-! # The Chamseddine–Connes cuts on the doubled carrier: `M₂(ℍ) ⊕ M₄(ℂ) → A_PS → A_F`

**Measured first** (`Formalization/computations/ncg_pati_salam_cut.py`, 2026-10-18; predictions written
before the run, all held). Chamseddine–Connes start the finite algebra at `M₂(ℍ) ⊕ M₄(ℂ)` and reach the
Standard Model algebra in two cuts: the grading gives `ℍ_R ⊕ ℍ_L ⊕ M₄(ℂ)` (Pati–Salam), and order-one with
a Majorana term gives `ℂ ⊕ ℍ ⊕ M₃(ℂ)`. This file runs both cuts on the tree's carrier, with the tree's
`Γm` and `diracCCM`.

**Proved (standard axioms only):**
* §1 `commute_gammaMix_iff`: an element of `M₂(ℍ) ⊕ M₄(ℂ)` is even for `Γm` iff its quaternionic matrix is
  block-diagonal, and then it acts as `A_PS` (`bimodLCC_eq_bimodLPS`). `M₄(ℂ)` passes automatically, since it
  acts on the left of antiparticles while `Γm` acts on the right there.
* §3 ★★ `orderOne_selects_AF`: every subset `S` with `A_F ⊆ S ⊆ A_PS` on which `diracCCM` is order-one is
  `A_F`. Two conditions do all the work (`mem_range_embedPS_of_orderOne`):
  * Colour cut, from the Yukawa block (`colour_eval`). Against the single element `(0, j, 0) ∈ A_F`, the
    double commutator is `K x (cP − Pc)`, with `P = e₀₀` the lepton slot. So `M₄(ℂ) → ℂ ⊕ M₃(ℂ)`.
  * `ℍ_R` cut, from the Majorana block on the diagonal (`diag_eval`). `[[D, π(a)], π°(a)]` on `(0, y)` is
    `−M y M` with `M = e₂₀ c − w e₂₀`. Its `(b, 0)` entries at `y = e₀ᵦ` are `−M_{b0}²`, so `q_R = diag(λ, λ̄)`
    with `λ` the lepton entry of `c`.
* §4 `[VW]` The selector is the Majorana term, not the Yukawa block:
  * `yukawaS` alone is order-one on all of `A_LR = ℍ_L ⊕ ℍ_R ⊕ ℂ ⊕ M₃(ℂ) ⊋ A_F` (`yukawaS_does_not_select_AF`);
  * `diracCCM` is not order-one on `A_LR` (`not_isOrderOnePSOn_diracCCM_ALR`).

**Precheck numbers** (complex `32 × 32`; `V` = elements of `A_PS` order-one against all of `A_F` in both
slots; "cut" = whether `u ↦ [[D, π(u)], π°(u)]` has a nonzero zero on `V/A_F`):

| `D` | `V` | `V/A_F` | selects |
|---|---|---|---|
| `diracCCM` (`Y_e = Y_R = 1`) | 28 | 4, no zero | `A_F` |
| generic `D(Y)` | 28 | 4, no zero | `A_F` |
| `T` alone | 40 | 16, no zero | `A_F` |
| `S` alone (`Y_e`) | 28 | 4, vanishes | `A_LR` |

Also measured: the forbidden `ν_L ↔ ν̄_L` term (`majoranaLH_offDiag`) is order-one on the **mirror** algebra
`ℂ_L ⊕ ℍ_R ⊕ M₃(ℂ)` and fails on `A_F`. The `ν_R` term does the reverse. So the Majorana block's placement
decides which `ℍ` is cut. The tree's `T` has sat at `ν_R` since 10-03 (`CCMDirac.lean`).

`[G]` **Not claimed:**
* The Chamseddine–Connes form of the result: uniqueness, up to automorphism, among *all* order-one
  subalgebras of maximal dimension. Proved here is maximality over `A_F`, at one point of `D(Y)`.
  The generic point is numerical (table).
* The quaternionic structure of `M₂(ℍ)` plays no role in the grading cut.

**Sources and naming fence.**
* Chamseddine–Connes, "Why the Standard Model" (arXiv:0706.3688): the start `M₂(ℍ) ⊕ M₄(ℂ)` and the two cuts.
* `[relayed 2026-10-18, not read at source]` Chamseddine–Connes–**Mukhanov**, "Quanta of Geometry"
  (arXiv:1409.2471; companion arXiv:1411.0977): `M₂(ℍ) ⊕ M₄(ℂ)` from a two-sided higher Heisenberg relation.
* ⚠ In this tree, **"CCM" means Connes–Chamseddine–Marcolli** (`diracCCM`, `IsOrderOneCCM`, `bimodLCCM`);
  never abbreviate the Mukhanov paper as CCM here.
* ⚠ The `Y` of `D(Y)` is the Yukawa parameter vector, not Mukhanov's Feynman-slashed coordinate.

**Mandate #8 on "the doubled carrier is `C₋`"** (the relayed suggestion):
* Source: `HFGen = M₄(ℂ) × M₄(ℂ)`, a Hilbert space: the `A`-bimodule, 32 complex dimensions.
* Target: `C₋ = M₄(ℂ)`, an algebra.
* Morphism: none, since they are different categories.
* What is true: `HFGen` is the Chamseddine–Connes `H_F` for `M₂(ℍ) ⊕ M₄(ℂ)`. `M₂(ℍ)` acts on the weak rows
  (`bimodLCC`), and `M₄(ℂ)` (`C₋`) acts on the lepton/colour index.
* Vacuity witness: `C₋` alone has no action on the weak rows, and §1 needs one.
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  The grading cut: `M₂(ℍ) ⊕ M₄(ℂ) → A_PS` -/

/-- The algebra `M₂(ℍ) ⊕ M₄(ℂ)` of the Chamseddine–Connes classification. -/
abbrev ACC : Type := Matrix (Fin 2) (Fin 2) (Quaternion ℝ) × Matrix (Fin 4) (Fin 4) ℂ

/-- `M₂(ℍ)` on the weak rows: quaternionic block `(0,0)` on `↑L ↓L`, block `(1,1)` on `↑R ↓R`. -/
noncomputable def m2hMat (Q : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) : HFBlock :=
  !![quatM2 (Q 0 0) 0 0, quatM2 (Q 0 0) 0 1, quatM2 (Q 0 1) 0 0, quatM2 (Q 0 1) 0 1;
     quatM2 (Q 0 0) 1 0, quatM2 (Q 0 0) 1 1, quatM2 (Q 0 1) 1 0, quatM2 (Q 0 1) 1 1;
     quatM2 (Q 1 0) 0 0, quatM2 (Q 1 0) 0 1, quatM2 (Q 1 1) 0 0, quatM2 (Q 1 1) 0 1;
     quatM2 (Q 1 0) 1 0, quatM2 (Q 1 0) 1 1, quatM2 (Q 1 1) 1 0, quatM2 (Q 1 1) 1 1]

/-- The Chamseddine–Connes action on `HFGen`, in the pattern of `bimodLPS`: `M₂(ℍ)` on the weak rows
of particles, `M₄(ℂ)` on antiparticles. -/
noncomputable def bimodLCC (a : ACC) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (L (R := ℝ) (m2hMat a.1)) (L (R := ℝ) a.2)

/-- The diagonal blocks of `Q`, read as an element of `A_PS`. -/
def psOfCC (a : ACC) : APS := (a.1 0 0, a.1 1 1, a.2)

/-- On block-diagonal `Q` the Chamseddine–Connes action is the Pati–Salam action. -/
theorem bimodLCC_eq_bimodLPS (a : ACC) (h01 : a.1 0 1 = 0) (h10 : a.1 1 0 = 0) :
    bimodLCC a = bimodLPS (psOfCC a) := by
  have h : m2hMat a.1 = weakPSMat (quatM2 (a.1 0 0)) (quatM2 (a.1 1 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2hMat, weakPSMat, h01, h10]
  simp only [bimodLCC, bimodLPS, psOfCC, h]

/-- The commutator with `Γm` lives on particles only, as the commutator of the weak matrix with `χ`.
On antiparticles `M₄(ℂ)` acts on the left and `Γm` on the right, so they commute. -/
theorem ringCommutator_bimodLCC_gammaMix (a : ACC) :
    ringCommutator (bimodLCC a) gammaMixGen
      = prodEnd (L (R := ℝ) (m2hMat a.1 * chiralityMatrix - chiralityMatrix * m2hMat a.1)) 0 := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · simp [bimodLCC, gammaMixGen, gammaF, ringCommutator, L, R_op, sub_mul, mul_assoc]
  · simp [bimodLCC, gammaMixGen, gammaF, ringCommutator, L, R_op, mul_assoc]

/-- ★ **The grading cut.** An element of `M₂(ℍ) ⊕ M₄(ℂ)` acts evenly for `Γm` iff its quaternionic
matrix is block-diagonal, i.e. iff it lies in `A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ)` (`bimodLCC_eq_bimodLPS`). -/
theorem commute_gammaMix_iff (a : ACC) :
    ringCommutator (bimodLCC a) gammaMixGen = 0 ↔ a.1 0 1 = 0 ∧ a.1 1 0 = 0 := by
  rw [ringCommutator_bimodLCC_gammaMix]
  constructor
  · intro h
    have hW : m2hMat a.1 * chiralityMatrix - chiralityMatrix * m2hMat a.1 = 0 := by
      have := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => (T (1, 0)).1) h
      simpa [L] using this
    have e : ∀ i j, (m2hMat a.1 * chiralityMatrix - chiralityMatrix * m2hMat a.1) i j = 0 :=
      fun i j => by rw [hW]; rfl
    have u00 : quatM2 (a.1 0 1) 0 0 = 0 := by
      have := e 0 2; simp [m2hMat, chiralityMatrix] at this; linear_combination (-1/2 : ℂ) * this
    have u01 : quatM2 (a.1 0 1) 0 1 = 0 := by
      have := e 0 3; simp [m2hMat, chiralityMatrix] at this; linear_combination (-1/2 : ℂ) * this
    have u10 : quatM2 (a.1 0 1) 1 0 = 0 := by
      have := e 1 2; simp [m2hMat, chiralityMatrix] at this; linear_combination (-1/2 : ℂ) * this
    have u11 : quatM2 (a.1 0 1) 1 1 = 0 := by
      have := e 1 3; simp [m2hMat, chiralityMatrix] at this; linear_combination (-1/2 : ℂ) * this
    have l00 : quatM2 (a.1 1 0) 0 0 = 0 := by
      have := e 2 0; simpa [m2hMat, chiralityMatrix] using this
    have l01 : quatM2 (a.1 1 0) 0 1 = 0 := by
      have := e 2 1; simpa [m2hMat, chiralityMatrix] using this
    have l10 : quatM2 (a.1 1 0) 1 0 = 0 := by
      have := e 3 0; simpa [m2hMat, chiralityMatrix] using this
    have l11 : quatM2 (a.1 1 0) 1 1 = 0 := by
      have := e 3 1; simpa [m2hMat, chiralityMatrix] using this
    refine ⟨quatM2_injective ?_, quatM2_injective ?_⟩ <;> rw [map_zero] <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simpa
  · rintro ⟨h01, h10⟩
    have hW : m2hMat a.1 * chiralityMatrix - chiralityMatrix * m2hMat a.1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2hMat, chiralityMatrix, h01, h10]
    rw [hW]
    refine LinearMap.ext fun p => ?_
    simp [L, prodEnd_apply]

/-! ## §2  The Pati–Salam right action and the order-one condition on subsets of `A_PS` -/

/-- `π°_PS(b) = J π_PS(b*) J⁻¹`: `M₄(ℂ)` on the right of particles, weak on the right of antiparticles. -/
noncomputable def bimodRPS (b : APS) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (R_op (R := ℝ) b.2.2) (R_op (R := ℝ) (weakPSMat (quatM2 b.1) (quatM2 b.2.1)))

/-- On the embedded `A_F`, the Pati–Salam right action is CCM's. -/
theorem bimodRPS_embedPS (b : AFinite) : bimodRPS (embedPS b) = bimodRCCM b := by
  simp only [bimodRPS, embedPS, bimodRCCM, quatM2_ofComplex, weakPSMat_reduce, piWeak_apply,
    piColour_apply]

/-- Order-one for the Pati–Salam pairing, on all pairs from a subset `S ⊆ A_PS`. -/
def IsOrderOnePSOn (D : HFGen →ₗ[ℝ] HFGen) (S : Set APS) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ringCommutator (ringCommutator D (bimodLPS a)) (bimodRPS b) = 0

/-- `A_F` passes: this is `isOrderOneCCM_diracCCM`, transported along `embedPS`. -/
theorem isOrderOnePSOn_diracCCM_AF : IsOrderOnePSOn diracCCM (Set.range embedPS) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [bimodLPS_embedPS, bimodRPS_embedPS]
  exact isOrderOneCCM_diracCCM a b

/-! ## §3  The order-one cut: `A_PS → A_F` -/

noncomputable def e03 : HFBlock := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

/-- The weak matrix of `b = (0, j, 0) ∈ A_F`. -/
noncomputable def weakJ : HFBlock := weakMat 0 qJ

/-- **Colour step, closed form.** Against `b = (0, j, 0)`, the double commutator on `(x, 0)` is
`K x (cP − Pc)` with `K = [e₁₃ + e₃₁, w_j]`, `P = e₀₀` the lepton slot, `c` the `M₄(ℂ)` part of `a`.
Only the Yukawa block contributes; `T` needs an antiparticle input. -/
theorem colour_eval (a : APS) (x : HFBlock) :
    ((ringCommutator (ringCommutator diracCCM (bimodLCCM (0, jQuat, 0))) (bimodRPS a)) (x, 0)).1
      = ((e13 + e31) * weakJ - weakJ * (e13 + e31)) * x * (a.2.2 * e00 - e00 * a.2.2) := by
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, diracCCM_apply, bimodLCCM,
    bimodRPS, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    piWeak_apply, piColour_apply, quatM2_jQuat, Prod.fst_sub, mul_zero, zero_mul, add_zero]
  rw [weakJ]
  noncomm_ring

theorem colour_K : (e13 + e31) * weakJ - weakJ * (e13 + e31) = -(e03 + !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [weakJ, weakMat, qJ, e13, e31, e03]

/-- **The colour cut.** Order-one against `(0, j, 0)` forces the `M₄(ℂ)` part to commute with the lepton
slot: no lepton–colour mixing, so `M₄(ℂ) → ℂ ⊕ M₃(ℂ)`. -/
theorem colour_entries_of_orderOne (a : APS)
    (h : ringCommutator (ringCommutator diracCCM (bimodLPS (embedPS (0, jQuat, 0)))) (bimodRPS a) = 0) :
    a.2.2 0 1 = 0 ∧ a.2.2 0 2 = 0 ∧ a.2.2 0 3 = 0 ∧ a.2.2 1 0 = 0 ∧ a.2.2 2 0 = 0 ∧ a.2.2 3 0 = 0 := by
  rw [bimodLPS_embedPS] at h
  have ev : ∀ (x : HFBlock) (i j : Fin 4),
      (((e13 + e31) * weakJ - weakJ * (e13 + e31)) * x * (a.2.2 * e00 - e00 * a.2.2)) i j = 0 := by
    intro x i j; rw [← colour_eval, h]; rfl
  rw [colour_K] at ev
  have h1 := ev e00 3 1
  have h2 := ev e00 3 2
  have h3 := ev e00 3 3
  have h4 := ev e01 3 0
  have h5 := ev e02 3 0
  have h6 := ev e03 3 0
  simp [e00, e01, e02, e03, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Diagonal step, closed form.** For any `a`, the double commutator `[[D, π(a)], π°(a)]` on `(0, y)`
is `−M y M` with `M = e₂₀ c − w e₂₀`: the Majorana block `T`, sandwiched. -/
theorem diag_eval (a : APS) (y : HFBlock) :
    ((ringCommutator (ringCommutator diracCCM (bimodLPS a)) (bimodRPS a)) (0, y)).1
      = -((e20 * a.2.2 - weakPSMat (quatM2 a.1) (quatM2 a.2.1) * e20) * y
          * (e20 * a.2.2 - weakPSMat (quatM2 a.1) (quatM2 a.2.1) * e20)) := by
  simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, diracCCM_apply, bimodLPS,
    bimodRPS, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    Prod.fst_sub, mul_zero, zero_mul, zero_add, add_zero]
  noncomm_ring

/-- **The `ℍ_R` cut.** `[[D, π(a)], π°(a)] = 0` forces `q_R`'s first column to be `(λ, 0)` with `λ` the
lepton entry of `c`: `ℍ_R → ℂ`, tied to the lepton slot. -/
theorem quatR_entries_of_orderOne (a : APS)
    (h : ringCommutator (ringCommutator diracCCM (bimodLPS a)) (bimodRPS a) = 0) :
    quatM2 a.2.1 0 0 = a.2.2 0 0 ∧ quatM2 a.2.1 1 0 = 0 := by
  have ev : ∀ (y : HFBlock) (i j : Fin 4),
      (-((e20 * a.2.2 - weakPSMat (quatM2 a.1) (quatM2 a.2.1) * e20) * y
          * (e20 * a.2.2 - weakPSMat (quatM2 a.1) (quatM2 a.2.1) * e20))) i j = 0 := by
    intro y i j; rw [← diag_eval, h]; rfl
  have h2 := ev e02 2 0
  have h3 := ev e03 3 0
  simp [e20, e02, e03, weakPSMat, Matrix.vecHead, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at h2 h3
  exact ⟨by linear_combination -h2, h3⟩

/-- `(0, j, 0)` with `j` in `ℍ_R` is not in `A_F`: `embedPS` puts only `re λ + (im λ)·i` there. -/
theorem jR_not_mem_range_embedPS :
    ((0 : Quaternion ℝ), jQuat, (0 : Matrix (Fin 4) (Fin 4) ℂ)) ∉ Set.range embedPS := by
  rintro ⟨c, hc⟩
  have := congrArg (fun a : APS => a.2.1.imJ) hc
  simp [embedPS, jQuat] at this

/-- ★ **Two conditions cut `A_PS` to `A_F`:** order-one against the single element `(0, j, 0) ∈ A_F`
(the colour cut) and the diagonal condition at `a` itself (the `ℍ_R` cut). -/
theorem mem_range_embedPS_of_orderOne (a : APS)
    (hcol : ringCommutator (ringCommutator diracCCM (bimodLPS (embedPS (0, jQuat, 0)))) (bimodRPS a) = 0)
    (hdiag : ringCommutator (ringCommutator diracCCM (bimodLPS a)) (bimodRPS a) = 0) :
    a ∈ Set.range embedPS := by
  obtain ⟨h01, h02, h03, h10, h20, h30⟩ := colour_entries_of_orderOne a hcol
  obtain ⟨hq0, hq1⟩ := quatR_entries_of_orderOne a hdiag
  refine ⟨(a.2.2 0 0, a.1, fun i j => a.2.2 i.succ j.succ), ?_⟩
  obtain ⟨qL, qR, c⟩ := a
  simp only at h01 h02 h03 h10 h20 h30 hq0 hq1 ⊢
  rw [quatM2_apply] at hq0 hq1
  have r0 := congrArg Complex.re hq0
  have i0 := congrArg Complex.im hq0
  have r1 := congrArg Complex.re hq1
  have i1 := congrArg Complex.im hq1
  simp [qI, qJ, qK, Matrix.algebraMap_matrix_apply, Complex.coe_algebraMap] at r0 i0 r1 i1
  simp only [embedPS, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · ext <;> simp [r0, i0, r1, i1]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [colourMat, h01, h02, h03, h10, h20, h30]

/-- ★★ **The order-one cut.** Every subset `S` with `A_F ⊆ S ⊆ A_PS` on which `diracCCM` is order-one
is `A_F`. -/
theorem orderOne_selects_AF (S : Set APS) (hS : Set.range embedPS ⊆ S)
    (h : IsOrderOnePSOn diracCCM S) : S = Set.range embedPS :=
  le_antisymm (fun a ha => mem_range_embedPS_of_orderOne a (h _ (hS ⟨_, rfl⟩) a ha) (h a ha a ha)) hS

/-! ## §4  Vacuity witnesses: the Yukawa block alone stops at `A_LR`; the Majorana term finishes -/

/-- The left–right algebra `A_LR = ℍ_L ⊕ ℍ_R ⊕ ℂ ⊕ M₃(ℂ)`: the `M₄(ℂ)` part commutes with the lepton
slot. -/
def ALR : Set APS := {a | a.2.2 * e00 = e00 * a.2.2}

theorem range_embedPS_subset_ALR : Set.range embedPS ⊆ ALR := by
  rintro _ ⟨a, rfl⟩
  exact (e00_mul_colourMat a.1 a.2.2).symm

theorem jR_mem_ALR : ((0 : Quaternion ℝ), jQuat, (0 : Matrix (Fin 4) (Fin 4) ℂ)) ∈ ALR := by
  simp [ALR]

/-- `[VW]` **The Yukawa block alone is order-one on all of `A_LR`.** It cuts `M₄(ℂ) → ℂ ⊕ M₃(ℂ)` (any
lepton–quark Yukawa difference does) but leaves `ℍ_R` whole. -/
theorem isOrderOnePSOn_yukawaS_ALR : IsOrderOnePSOn yukawaS ALR := by
  intro a ha b hb
  simp only [ALR, Set.mem_setOf_eq] at ha hb
  have ha' : ∀ X : HFBlock, a.2.2 * (e00 * X) = e00 * (a.2.2 * X) := fun X => by
    rw [← mul_assoc, ha, mul_assoc]
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, yukawaS, mk4_apply, yukawaE,
      yukawaEBar, bimodLPS, bimodRPS, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.mulLeftRight_apply,
      LinearMap.zero_apply, add_zero, zero_add, Prod.fst_sub, Prod.fst_zero, mul_add, add_mul,
      sub_mul, mul_sub, mul_assoc, hb]
    abel
  · simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, yukawaS, mk4_apply, yukawaE,
      yukawaEBar, bimodLPS, bimodRPS, prodEnd_apply, L, R_op, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.add_apply, LinearMap.mulLeftRight_apply,
      LinearMap.zero_apply, add_zero, zero_add, Prod.snd_sub, Prod.snd_zero, mul_add, add_mul,
      sub_mul, mul_sub, mul_assoc, ha']
    abel

/-- `[VW]` So the Yukawa block alone does **not** select `A_F`: a strictly larger order-one subset exists. -/
theorem yukawaS_does_not_select_AF :
    ∃ S : Set APS, Set.range embedPS ⊂ S ∧ IsOrderOnePSOn yukawaS S :=
  ⟨ALR, ⟨range_embedPS_subset_ALR, fun hsub => jR_not_mem_range_embedPS (hsub jR_mem_ALR)⟩,
    isOrderOnePSOn_yukawaS_ALR⟩

/-- `[VW]` **…and adding the `ν_R` Majorana term breaks `A_LR`**: `diracCCM` is not order-one on it. -/
theorem not_isOrderOnePSOn_diracCCM_ALR : ¬ IsOrderOnePSOn diracCCM ALR := fun h =>
  jR_not_mem_range_embedPS (orderOne_selects_AF ALR range_embedPS_subset_ALR h ▸ jR_mem_ALR)

end Compatibility.NCG
