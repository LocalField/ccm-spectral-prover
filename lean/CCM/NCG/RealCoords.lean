import CCM.NCG.DiracFamily

/-!
# The authority's real coordinates, operators from sparse data, and the CCM subspace

Harness link 1 (`harness/README.md`). The model stores its basis as 64×64 integer matrices in the real
coordinates of `computations/` (`admissible_basis_ccm.npz`). This file fixes those coordinates in Lean,
turns sparse `(row, column, value)` data into an operator on `HFGen` (`opOfTriples`), and proves that
`IsCCMDirac` is closed under real linear combinations (`IsCCMDirac.sum`). The generated file
`ModelBasis.lean` then identifies each stored basis element with `diracY` at one coordinate.

**Coordinates.** Index `k = 32·c + 2·(4i + j) + part`: copy `c ∈ {0, 1}`, block entry `(i, j)`, `part = 0`
for the real part and `1` for the imaginary part (`ncg_ccm_dirac_space.check_full`, `Mi`).
-/

namespace Compatibility.NCG

open Matrix

/-! ## §1  Coordinates -/

/-- Block row of coordinate `k`. -/
def kRow (k : Fin 64) : Fin 4 := ⟨k.val % 32 / 8, by omega⟩
/-- Block column of coordinate `k`. -/
def kCol (k : Fin 64) : Fin 4 := ⟨k.val % 8 / 2, by omega⟩

/-- The entry `(i, j)` of a block, as a real-linear map to `ℂ`. -/
def entryLin (i j : Fin 4) : HFBlock →ₗ[ℝ] ℂ where
  toFun x := x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The real coordinate functional `p ↦ p_k`. -/
noncomputable def coordLin (k : Fin 64) : HFGen →ₗ[ℝ] ℝ :=
  (if k.val % 2 = 0 then Complex.reLm else Complex.imLm) ∘ₗ entryLin (kRow k) (kCol k) ∘ₗ
    (if k.val < 32 then LinearMap.fst ℝ HFBlock HFBlock else LinearMap.snd ℝ HFBlock HFBlock)

/-- The real basis vector of coordinate `k`. -/
noncomputable def realBasis (k : Fin 64) : HFGen :=
  let m : HFBlock := single (kRow k) (kCol k) (if k.val % 2 = 0 then (1 : ℂ) else Complex.I)
  if k.val < 32 then (m, 0) else (0, m)

/-- The operator with matrix entries `M[r][c] = s` for each listed `(r, c, s)`, in these coordinates. -/
noncomputable def opOfTriples (L : List (Fin 64 × Fin 64 × ℤ)) : HFGen →ₗ[ℝ] HFGen :=
  (L.map fun t => ((t.2.2 : ℤ) : ℝ) • LinearMap.smulRight (coordLin t.2.1) (realBasis t.1)).sum

/-! ## §1b  Evaluation lemmas used by the generated identification proofs -/

theorem e02_eq_single : e02 = single 0 2 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e02]
theorem e00_eq_single : e00 = single 0 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e00]
theorem e20_eq_single : e20 = single 2 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e20]
theorem e13_eq_single : e13 = single 1 3 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e13]
theorem e31_eq_single : e31 = single 3 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [e31]
theorem ePc_eq_single : ePc = single 1 1 1 + single 2 2 1 + single 3 3 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ePc]

@[simp] theorem opOfTriples_nil : opOfTriples [] = 0 := by simp [opOfTriples]

@[simp] theorem opOfTriples_cons (t : Fin 64 × Fin 64 × ℤ) (L : List (Fin 64 × Fin 64 × ℤ)) :
    opOfTriples (t :: L) =
      ((t.2.2 : ℤ) : ℝ) • LinearMap.smulRight (coordLin t.2.1) (realBasis t.1) + opOfTriples L := by
  simp [opOfTriples]

theorem coordLin_apply (k : Fin 64) (p : HFGen) : coordLin k p =
    (if k.val % 2 = 0 then Complex.re else Complex.im)
      ((if k.val < 32 then p.1 else p.2) (kRow k) (kCol k)) := by
  unfold coordLin; split_ifs <;> rfl

/-! ## §2  The CCM condition set is a real subspace -/

theorem frobPairGen_add_left (a b q : HFGen) :
    frobPairGen (a + b) q = frobPairGen a q + frobPairGen b q := by
  simp only [frobPairGen, Prod.fst_add, Prod.snd_add, frobPair_add_left]; ring

theorem frobPairGen_smul_left (r : ℝ) (a q : HFGen) :
    frobPairGen (r • a) q = r * frobPairGen a q := by
  have h1 : frobPair (r • a.1) q.1 = r * frobPair a.1 q.1 := by
    rw [show (r • a.1 : HFBlock) = (r : ℂ) • a.1 from (RCLike.real_smul_eq_coe_smul r a.1),
      frobPair_smul_left]; simp
  have h2 : frobPair (r • a.2) q.2 = r * frobPair a.2 q.2 := by
    rw [show (r • a.2 : HFBlock) = (r : ℂ) • a.2 from (RCLike.real_smul_eq_coe_smul r a.2),
      frobPair_smul_left]; simp
  simp only [frobPairGen, Prod.smul_fst, Prod.smul_snd, h1, h2]; ring

theorem frobPairGen_add_right (p a b : HFGen) :
    frobPairGen p (a + b) = frobPairGen p a + frobPairGen p b := by
  simp only [frobPairGen, Prod.fst_add, Prod.snd_add, frobPair_add_right]; ring

theorem frobPairGen_smul_right (r : ℝ) (p a : HFGen) :
    frobPairGen p (r • a) = r * frobPairGen p a := by
  have h1 : frobPair p.1 (r • a.1) = r * frobPair p.1 a.1 := by
    rw [show (r • a.1 : HFBlock) = (r : ℂ) • a.1 from (RCLike.real_smul_eq_coe_smul r a.1),
      frobPair_smul_right]
  have h2 : frobPair p.2 (r • a.2) = r * frobPair p.2 a.2 := by
    rw [show (r • a.2 : HFBlock) = (r : ℂ) • a.2 from (RCLike.real_smul_eq_coe_smul r a.2),
      frobPair_smul_right]
  simp only [frobPairGen, Prod.smul_fst, Prod.smul_snd, h1, h2]; ring

theorem IsCCMDirac.zero : IsCCMDirac 0 where
  selfAdjoint p q := by simp [frobPairGen, frobPair]
  cLinear p := by simp
  odd := by simp [IsOddFor]
  realStructure := by simp
  commuteCF l := by simp
  orderOne a b := by simp [ringCommutator]

theorem IsCCMDirac.add {D D' : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (h' : IsCCMDirac D') :
    IsCCMDirac (D + D') where
  selfAdjoint p q := by
    simp only [LinearMap.add_apply, frobPairGen_add_left, frobPairGen_add_right, Complex.add_re,
      h.selfAdjoint p q, h'.selfAdjoint p q]
  cLinear p := by simp only [LinearMap.add_apply, h.cLinear p, h'.cLinear p, smul_add]
  odd := by
    have := h.odd; have := h'.odd; unfold IsOddFor at *
    rw [mul_add, add_mul]
    calc gammaMixGen * D + gammaMixGen * D' + (D * gammaMixGen + D' * gammaMixGen)
        = (gammaMixGen * D + D * gammaMixGen) + (gammaMixGen * D' + D' * gammaMixGen) := by abel
      _ = 0 := by rw [h.odd, h'.odd, add_zero]
  realStructure := by rw [mul_add, add_mul, h.realStructure, h'.realStructure]
  commuteCF l := by rw [add_mul, mul_add, h.commuteCF l, h'.commuteCF l]
  orderOne a b := by
    have e1 := h.orderOne a b; have e2 := h'.orderOne a b
    simp only [ringCommutator_eq_lie] at e1 e2 ⊢
    rw [add_lie, add_lie, e1, e2, add_zero]

theorem IsCCMDirac.smul {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) (r : ℝ) : IsCCMDirac (r • D) where
  selfAdjoint p q := by
    simp only [LinearMap.smul_apply, frobPairGen_smul_left, frobPairGen_smul_right, Complex.re_ofReal_mul,
      h.selfAdjoint p q]
  cLinear p := by simp only [LinearMap.smul_apply, h.cLinear p, smul_comm r Complex.I]
  odd := by
    have := h.odd; unfold IsOddFor at *
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, this, smul_zero]
  realStructure := by rw [mul_smul_comm, smul_mul_assoc, h.realStructure]
  commuteCF l := by rw [smul_mul_assoc, mul_smul_comm, h.commuteCF l]
  orderOne a b := by
    have e := h.orderOne a b
    refine LinearMap.ext fun p => ?_
    have ep := congrArg (fun T : HFGen →ₗ[ℝ] HFGen => r • T p) e
    simp only [ringCommutator, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul, LinearMap.zero_apply, smul_sub, smul_zero] at ep ⊢
    exact ep

/-- **The CCM condition set is closed under real linear combinations.** -/
theorem IsCCMDirac.sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (D : ι → HFGen →ₗ[ℝ] HFGen)
    (h : ∀ i ∈ s, IsCCMDirac (D i)) : IsCCMDirac (∑ i ∈ s, c i • D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCCMDirac.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self i s)).smul (c i)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## §3  Bridge to the existing KO structures -/

/-- Every CCM Dirac operator carries the KO-6 sign data of `CCMDirac.lean` against `Γm`. -/
theorem IsCCMDirac.isKOSigns {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) :
    IsKOSigns 1 1 (-1) swapJ D gammaMixGen where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  sign_eps'' := Or.inr rfl
  G_sq := gammaMixGen_mul_self
  J_sq := swapJ_mul_swapJ
  J_D := by rw [one_smul]; exact h.realStructure
  J_G := swapJ_gammaMixGen
  D_odd := h.odd

/-- … and the real structure of `DoubledKO.lean`. -/
theorem IsCCMDirac.isKORealStructureGen {D : HFGen →ₗ[ℝ] HFGen} (h : IsCCMDirac D) :
    IsKORealStructureGen 1 1 swapJ D where
  antiunitary := swapJ_antiunitary
  sign_eps := Or.inl rfl
  sign_eps' := Or.inl rfl
  J_sq := swapJ_mul_swapJ
  J_D := by rw [one_smul]; exact h.realStructure
  J_gamma_conj := swapJ_gammaGen_conj

end Compatibility.NCG
