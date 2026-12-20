import CCM.Fuzzy.RealForm

/-!
# The `ν_R` blocks of the real-form gauge field and the commutant zero modes of `D_∇`

Prereg `real_form_scan.md` §13 (mechanism SUPPORTED on the scan, §13.5). This file proves the algebraic half.

* §1 `piF_col`, `piFo_col`: `ν_R` (unit 8 = copy 1, (↑R, lepton)) and `ν̄_R` (unit 18 = copy 2, (lepton, ↑R)) are
  eigenvectors of every `π_F(a)` and every `π_F°(b)`, with eigenvalue the ℂ-component (`a.1`, `b.1`).
* §2 `physMap_psi_mulVec_nu`: on `M_N ⊗ e_ν` the real-form gauge field `∇ = ψ(M) + Jψ(M)J⁻¹` (`physMap`) acts as
  `Y ↦ aY + Yaᴴ` with `a = M.map Prod.fst` (the lepton-number field). For anti-Hermitian `a` this is `ad(a)`.
* §3 `cliffD_nu_mulVec`: if `a_μY + Ya_μᴴ = 0` for all `μ`, then `e_α ⊗ vec(Y) ⊗ e_ν` is a zero mode of
  `D_∇ = Σ γ^μ ⊗ ∇_μ` (`cliffD ∇ 0`), for every spinor index `α` and both `ν`.
* §4 `finrank_ker_ge`: `dim ker D_∇ ≥ 8 · dim C(a)`, where `C(a)` is the joint solution space. Hence
  `eight_le_finrank_ker` (`N ≥ 1`, anti-Hermitian `a_μ`: `Y = 1` gives the 8 structural zeros) and
  `eight_mul_le_finrank_ker` (jointly diagonalisable `a_μ`: `≥ 8N`, i.e. `8(N − 1)` beyond the structural 8).

What is NOT here: the near-zero (approximate-commutant) version, and why the `a_μ` commute at strong coupling.
-/

open Matrix Compatibility.NCG Module
open scoped Kronecker

namespace CCM.Fuzzy

variable {N : ℕ}

/-! ## §1  `π_F` and `π_F°` on `ν_R` and `ν̄_R` -/

/-- The two neutrino units: `ν_R = 8` and `ν̄_R = 18`. -/
def IsNu (k : Fin 32) : Prop := k = 8 ∨ k = 18

theorem bimodL_cu_8 (a : AFinite) : bimodLCCM a (cu 8) = a.1 • cu 8 := by
  have hr : cRow 8 = 2 := by decide
  have hc : cCol 8 = 0 := by decide
  have hp : cpy 8 = 0 := by decide
  have hi : cIdx 0 2 0 = 8 := by decide
  rw [bimodL_cu, hr, hc, hp, lmat_8, piWeak_apply, Fin.sum_univ_four]
  simp [weakMat, hi]

theorem bimodL_cu_18 (a : AFinite) : bimodLCCM a (cu 18) = a.1 • cu 18 := by
  have hr : cRow 18 = 0 := by decide
  have hc : cCol 18 = 2 := by decide
  have hp : cpy 18 = 1 := by decide
  have hi : cIdx 1 0 2 = 18 := by decide
  rw [bimodL_cu, hr, hc, hp, lmat_18, piColour_apply, Fin.sum_univ_four]
  simp [colourMat, hi]

theorem bimodR_cu_8 (b : AFinite) : bimodRCCM b (cu 8) = b.1 • cu 8 := by
  have hr : cRow 8 = 2 := by decide
  have hc : cCol 8 = 0 := by decide
  have hp : cpy 8 = 0 := by decide
  have hi : cIdx 0 2 0 = 8 := by decide
  rw [bimodR_cu, hr, hc, hp, rmat_8, piColour_apply, Fin.sum_univ_four]
  simp [colourMat, hi]

theorem bimodR_cu_18 (b : AFinite) : bimodRCCM b (cu 18) = b.1 • cu 18 := by
  have hr : cRow 18 = 0 := by decide
  have hc : cCol 18 = 2 := by decide
  have hp : cpy 18 = 1 := by decide
  have hi : cIdx 1 0 2 = 18 := by decide
  rw [bimodR_cu, hr, hc, hp, rmat_18, piWeak_apply, Fin.sum_univ_four]
  simp [weakMat, hi]

private theorem ccoef_smul_cu (c : ℂ) (k f : Fin 32) : ccoef f (c • cu k) = if f = k then c else 0 := by
  rw [ccoef_csmul, ccoef_cu]
  by_cases h : f = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- ★ **The column of `π_F(a)` at `ν` is `a.1 · e_ν`.** -/
theorem piF_col (a : AFinite) {k : Fin 32} (hk : IsNu k) (f : Fin 32) :
    piF a f k = if f = k then a.1 else 0 := by
  show ccoef f (bimodLCCM a (cu k)) = _
  rcases hk with rfl | rfl
  · rw [bimodL_cu_8, ccoef_smul_cu]
  · rw [bimodL_cu_18, ccoef_smul_cu]

/-- ★ **The column of `π_F°(b)` at `ν` is `b.1 · e_ν`.** -/
theorem piFo_col (b : AFinite) {k : Fin 32} (hk : IsNu k) (f : Fin 32) :
    piFo b f k = if f = k then b.1 else 0 := by
  show ccoef f (bimodRCCM b (cu k)) = _
  rcases hk with rfl | rfl
  · rw [bimodR_cu_8, ccoef_smul_cu]
  · rw [bimodR_cu_18, ccoef_smul_cu]

/-! ## §2  The real-form gauge field on `M_N ⊗ e_ν` -/

/-- `vec(Y) ⊗ e_k` on `M_N ⊗ H_F` (row-major `vec`, as `adL`). -/
def nuVec (k : Fin 32) (Y : Matrix (Fin N) (Fin N) ℂ) : (Fin N × Fin N) × Fin 32 → ℂ :=
  fun x => if x.2 = k then Y x.1.1 x.1.2 else 0

/-- ★★ **On `M_N ⊗ e_ν`, `∇ = ψ(M) + Jψ(M)J⁻¹` acts as `Y ↦ aY + Yaᴴ`, `a = M.map Prod.fst`.** -/
theorem physMap_psi_mulVec_nu (M : Matrix (Fin N) (Fin N) AFinite) {k : Fin 32} (hk : IsNu k)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    physMap N (psi N M) *ᵥ nuVec k Y = nuVec k (M.map Prod.fst * Y + Y * (M.map Prod.fst)ᴴ) := by
  have hX : physMap N (psi N M) = psi N M + (fiberMF N).jF (psi N M) := rfl
  funext x
  obtain ⟨⟨a, b⟩, f⟩ := x
  simp only [mulVec, dotProduct, hX, Matrix.add_apply, nuVec, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, psi_apply, jF_psi_apply, piF_col _ hk, piFo_col _ hk]
  by_cases hf : f = k
  · subst hf
    simp only [if_true, Matrix.mul_apply, Matrix.map_apply, conjTranspose_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Prod.fst_star]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm]
  · simp [hf]

/-- For anti-Hermitian `a`, the ν-block action is `ad(a)`. -/
theorem nu_action_ad {a : Matrix (Fin N) (Fin N) ℂ} (ha : aᴴ = -a) (Y : Matrix (Fin N) (Fin N) ℂ) :
    a * Y + Y * aᴴ = a * Y - Y * a := by
  rw [ha, Matrix.mul_neg, sub_eq_add_neg]

/-! ## §3  Zero modes of `D_∇` -/

/-- The joint solution space `{Y | ∀ μ, a_μY + Ya_μᴴ = 0}` (the joint commutant for anti-Hermitian `a_μ`). -/
noncomputable def nuOp (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mulLeft ℂ A + LinearMap.mulRight ℂ Aᴴ

noncomputable def nuComm (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  ⨅ μ, LinearMap.ker (nuOp (A μ))

theorem mem_nuComm {A : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {Y : Matrix (Fin N) (Fin N) ℂ} :
    Y ∈ nuComm A ↔ ∀ μ, A μ * Y + Y * (A μ)ᴴ = 0 := by
  simp [nuComm, nuOp, Submodule.mem_iInf]

theorem kron_mulVec_fiber {κ : Type*} [Fintype κ] (G : Matrix (Fin 4) (Fin 4) ℂ) (X : Matrix κ κ ℂ)
    (w : Fin 4 → κ → ℂ) :
    (G ⊗ₖ X) *ᵥ (fun x : Fin 4 × κ => w x.1 x.2) = fun x => ∑ β, G x.1 β * (X *ᵥ w β) x.2 := by
  funext x
  obtain ⟨α, p⟩ := x
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- ★★ **Commutant zero modes.** If each `Z α` solves `a_μY + Ya_μᴴ = 0` for all `μ`, then
`Σ_α e_α ⊗ vec(Z α) ⊗ e_ν` is in the kernel of `D_∇ = Σ γ^μ ⊗ ∇_μ`. -/
theorem cliffD_nu_mulVec (M : Fin 4 → Matrix (Fin N) (Fin N) AFinite) {k : Fin 32} (hk : IsNu k)
    (Z : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (hZ : ∀ α, Z α ∈ nuComm (fun μ => (M μ).map Prod.fst)) :
    cliffD (fun μ => physMap N (psi N (M μ))) 0 *ᵥ (fun x => nuVec k (Z x.1) x.2) = 0 := by
  have hD : cliffD (fun μ => physMap N (psi N (M μ))) 0 = ∑ μ, gam μ ⊗ₖ physMap N (psi N (M μ)) := by
    simp only [cliffD, kronecker_zero, add_zero]
  have hterm : ∀ μ, (gam μ ⊗ₖ physMap N (psi N (M μ))) *ᵥ
      (fun x : Fin 4 × ((Fin N × Fin N) × Fin 32) => nuVec k (Z x.1) x.2) = 0 := by
    intro μ
    rw [kron_mulVec_fiber (gam μ) _ (fun β => nuVec k (Z β))]
    funext x
    simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [physMap_psi_mulVec_nu _ hk, (mem_nuComm.1 (hZ β)) μ]
    simp [nuVec]
  rw [hD, Matrix.sum_mulVec]
  exact Finset.sum_eq_zero fun μ _ => hterm μ

/-! ## §4  Dimension count -/

/-- The zero modes of §3 for both neutrino units, as a linear map from `(Fin 2 → Fin 4 → C(a))`. -/
noncomputable def nuEmbed (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    (Fin 2 → Fin 4 → nuComm A) →ₗ[ℂ] (Fin 4 × ((Fin N × Fin N) × Fin 32) → ℂ) where
  toFun Z x := ∑ c, nuVec (![8, 18] c) (Z c x.1 : Matrix (Fin N) (Fin N) ℂ) x.2
  map_add' Z Z' := by
    funext x
    simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib, nuVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  map_smul' r Z := by
    funext x
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, nuVec]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp

theorem nuIdx_isNu (c : Fin 2) : IsNu (![8, 18] c) := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem nuEmbed_injective (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Function.Injective (nuEmbed A) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  funext c α
  apply Subtype.ext
  ext i j
  have h := congrFun hZ (α, ((i, j), ![8, 18] c))
  have hinj : ∀ c' : Fin 2, (![8, 18] c = (![8, 18] c' : Fin 32)) ↔ c' = c := by
    intro c'; fin_cases c <;> fin_cases c' <;> decide
  simp only [nuEmbed, LinearMap.coe_mk, AddHom.coe_mk, nuVec, hinj, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Pi.zero_apply] at h
  simpa using h

/-- ★★ **`dim ker D_∇ ≥ 8 · dim C(a)`**, `a_μ = (M μ).map Prod.fst` (2 neutrino units × 4 spinor components). -/
theorem finrank_ker_ge (M : Fin 4 → Matrix (Fin N) (Fin N) AFinite) :
    8 * finrank ℂ (nuComm (fun μ => (M μ).map Prod.fst)) ≤
      finrank ℂ (LinearMap.ker (toLin' (cliffD (fun μ => physMap N (psi N (M μ))) 0))) := by
  set A := fun μ => (M μ).map Prod.fst
  have hker : ∀ Z, nuEmbed A Z ∈ LinearMap.ker (toLin' (cliffD (fun μ => physMap N (psi N (M μ))) 0)) := by
    intro Z
    rw [LinearMap.mem_ker, toLin'_apply]
    have hsplit : nuEmbed A Z = ∑ c, (fun x : Fin 4 × ((Fin N × Fin N) × Fin 32) =>
        nuVec (![8, 18] c) (Z c x.1 : Matrix (Fin N) (Fin N) ℂ) x.2) := by
      funext x; simp [nuEmbed, Finset.sum_apply]
    rw [hsplit, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun c _ => cliffD_nu_mulVec M (nuIdx_isNu c) _ fun α => (Z c α).2
  have hinj := LinearMap.finrank_le_finrank_of_injective
    (f := (nuEmbed A).codRestrict _ hker) (fun Z Z' h => nuEmbed_injective A (congrArg Subtype.val h))
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hinj
  omega

/-- ★ **The 8 structural zeros.** For anti-Hermitian `a_μ` and `N ≥ 1`, `Y = 1` solves every condition. -/
theorem eight_le_finrank_ker (M : Fin 4 → Matrix (Fin N) (Fin N) AFinite) (hN : 0 < N)
    (ha : ∀ μ, ((M μ).map Prod.fst)ᴴ = -(M μ).map Prod.fst) :
    8 ≤ finrank ℂ (LinearMap.ker (toLin' (cliffD (fun μ => physMap N (psi N (M μ))) 0))) := by
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ nuComm (fun μ => (M μ).map Prod.fst) := by
    rw [mem_nuComm]; intro μ; rw [ha μ]; simp
  have hne : (1 : Matrix (Fin N) (Fin N) ℂ) ≠ 0 := by
    intro h
    have := congrFun (congrFun h ⟨0, hN⟩) ⟨0, hN⟩
    simp at this
  have hpos : 0 < finrank ℂ (nuComm (fun μ => (M μ).map Prod.fst)) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => hne (congrArg Subtype.val h)⟩
  have := finrank_ker_ge M
  omega

/-- ★★ **The `8N` count.** If the `a_μ` are anti-Hermitian and jointly diagonalisable, `a_μ = U·diag(d_μ)·U⁻¹`,
then `dim ker D_∇ ≥ 8N`: the 8 structural zeros plus `8(N − 1)` commutant zero modes. -/
theorem eight_mul_le_finrank_ker (M : Fin 4 → Matrix (Fin N) (Fin N) AFinite)
    (ha : ∀ μ, ((M μ).map Prod.fst)ᴴ = -(M μ).map Prod.fst) {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsUnit U.det)
    {d : Fin 4 → Fin N → ℂ} (hd : ∀ μ, (M μ).map Prod.fst = U * diagonal (d μ) * U⁻¹) :
    8 * N ≤ finrank ℂ (LinearMap.ker (toLin' (cliffD (fun μ => physMap N (psi N (M μ))) 0))) := by
  have hl : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have hr : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  let φ : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    (LinearMap.mulRight ℂ U⁻¹).comp ((LinearMap.mulLeft ℂ U).comp (diagonalLinearMap (Fin N) ℂ ℂ))
  have hφ : ∀ x, φ x = U * diagonal x * U⁻¹ := fun x => rfl
  have hmem : ∀ x, φ x ∈ nuComm (fun μ => (M μ).map Prod.fst) := by
    intro x
    rw [mem_nuComm]; intro μ
    rw [ha μ, hφ, hd μ]
    have hc : diagonal (d μ) * diagonal x = diagonal x * diagonal (d μ) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
    have e1 : U * diagonal (d μ) * U⁻¹ * (U * diagonal x * U⁻¹) = U * (diagonal (d μ) * diagonal x) * U⁻¹ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U⁻¹ U, hl, Matrix.one_mul]
    have e2 : U * diagonal x * U⁻¹ * (U * diagonal (d μ) * U⁻¹) = U * (diagonal x * diagonal (d μ)) * U⁻¹ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U⁻¹ U, hl, Matrix.one_mul]
    rw [Matrix.mul_neg, e1, e2, hc, add_neg_cancel]
  have hinj : Function.Injective (φ.codRestrict _ hmem) := by
    intro x y h
    have h' : U * diagonal x * U⁻¹ = U * diagonal y * U⁻¹ := congrArg Subtype.val h
    have h'' : diagonal x = diagonal y := by
      have := congrArg (fun X => U⁻¹ * X * U) h'
      simp only [Matrix.mul_assoc] at this
      simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul, Matrix.mul_one] using this
    exact diagonal_injective h''
  have hN := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hN
  have := finrank_ker_ge M
  omega

end CCM.Fuzzy
