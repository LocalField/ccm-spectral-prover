# Claims

Every claim this repository makes, with its evidence. One row is one claim.

- **proved**: the Lean names in the row. [`lean/Audit.lean`](lean/Audit.lean) checks that each depends on no axioms
  beyond `propext`, `Classical.choice` and `Quot.sound`.
- **measured**: a floating-point check in `model/spectral/test_spectral.py`.
- **open**: not claimed.

A test listed next to a Lean name checks that the Python objects agree with the theorem; the theorem is the authority.

**Notation.** CCM is Chamseddine–Connes–Marcolli, hep-th/0610241. A_F = ℂ ⊕ ℍ ⊕ M₃(ℂ), with elements (λ, q, m).
A_PS = ℍ ⊕ ℍ ⊕ M₄(ℂ). H_F is one generation, 32 complex dimensions. The grading γ is `gammaMixGen` in Lean, and J is
`swapJ`. The couplings Y are (Y_ν, Y_e, Y_u, Y_d, Y_R): four Dirac couplings and one Majorana. Lean names are in
`Compatibility.NCG` or `Compatibility.FiniteDim` for F, and in `CCM.Fuzzy` for the product.

## The finite triple F

### Dirac operators and the condition set

| claim | status | Lean | test |
|---|---|---|---|
| An operator on H_F satisfies the CCM condition set iff it is D(θ) for some θ ∈ ℝ¹⁰, and D(Y) determines Y | proved | `isCCMDirac_iff_modelOp`, `diracY_injective` | `test_ccm_conditions_hold_on_DY`, `test_ccm_dimension_is_ten_in_yukawa_coordinates` |
| D(θ) satisfies the CCM condition set for every θ | proved | `isCCMDirac_modelOp` (via `modelTriples_eq`) | `test_ccm_basis_matches_formalization` |
| The elements of M₂(ℍ) ⊕ M₄(ℂ) that commute with the grading are exactly the Pati–Salam algebra A_PS | proved | `commute_gammaMix_iff` | — |
| Among the algebras A_F ⊆ S ⊆ A_PS, only A_F satisfies order one with the CCM Dirac operator | proved | `orderOne_selects_AF` | — |

### Real structure and Clifford algebras

| claim | status | Lean | test |
|---|---|---|---|
| If J relates two representations as a real structure, then J is invertible and the two ranges have equal dimension. Every representation and its opposite have such a J; the pair (piWeak, piColour) has none | proved | `comp_inv_eq_id_of_JRealStructure`, `inv_comp_eq_id_of_JRealStructure`, `finrank_range_eq_of_JRealStructure`, `jRealStructure_conjTransposeJ`, `not_JRealStructure_piWeak_piColour_of_finrank` (`lean/CCM/NCG/JCoherence.lean`) | — |
| Cl(0,5) ≅ M₄(ℂ), and Cl(5,0) maps onto M₂(ℍ) with the volume element sent to −1. The first map is a *-map for Mathlib's Clifford star, the second for reversion (and not for Mathlib's star) | proved | `cliffMinusEquiv` (`cliffMinus_surjective`, `cliffMinus_injective`, `finrank_clifford_five`), `cliffPlus_surjective`, `cliffPlus_volume`, `cliffMinus_star`, `cliffPlus_reverse`, `cliffPlus_star_ne` (`lean/CCM/NCG/SlashClifford.lean`) | — |
| On M₂(ℍ) ⊕ M₄(ℂ): J π(a) J⁻¹ = π°(a*), and order zero holds | proved | `swapJ_bimodLCC`, `bimodRCC_eq_bimodRPS`, `commute_bimodLCC_bimodRCC` (`lean/CCM/NCG/ACCRealStructure.lean`) | — |

### K-theory and Poincaré duality

| claim | status | Lean | test |
|---|---|---|---|
| The KO-dimension-6 pairing Tr(γ e J f J⁻¹) on (e₁, e₂, f₃) is antisymmetric, with determinant 0 and radical e₁ + e₂ − f₃. The lepton and quark classes are each degenerate and are non-degenerate together (CCM Cor 2.31; one generation, matrices equal to −(2.48)) | proved | `pairOp_apply`, `pairing_gen`, `pairMat_det`, `pairMat_radical`, `lepR_comm_diracY` (and `_bimodLCCM`, `_bimodRCCM`, `_swapJ`, `_gammaMix`), `pairing_eq_add`, `pairing1_gen`, `pairing3_gen`, `jointly_nondegenerate`, `pairMat1_radical`, `pairMat3_radical`, `traceC_mulLeftRight` (`lean/CCM/NCG/KOPairing.lean`) | — |
| The pairing is invariant under Murray–von Neumann equivalence in either argument. On self-adjoint elements it is a function of the coordinates (λ, Re q, tr m) | proved | `pairing_mvn_left`, `pairing_mvn_right`, `wF_mvn`, `cF_mvn`, `pairing_eq_wc`, `pairing_selfAdjoint`, `proj_parts`, `mvn_witness` (`lean/CCM/NCG/KOClasses.lean`) | — |
| Hermitian idempotents in M_n(ℂ) with equal trace are Murray–von Neumann equivalent. Projections of A_F are equivalent iff (λ, Re q, tr m) agree | proved | `mvn_of_trace_eq`, `mvn_iff_coords`, `mvn_diagonal_eigenvalues`, `eigenvalues_idem`, `mvn_diagonal_perm`, `exists_perm_of_card_eq`, `MvN.trans`, `MvN.symm` (`lean/CCM/NCG/KOSpectral.lean`) | — |
| Every projection p of M_k(ℂ) or M_k(ℍ) is v vᴴ with vᴴ v = 1 and Re tr p columns. Two projections, of any sizes, are equivalent iff their real traces agree | proved | `exists_isometry`, `mvnRect_iff_reTr`, `quat_witness`, `not_mvn_quatE_one` (`lean/CCM/NCG/PeelRank.lean`) | — |
| The projection monoid V(A) and its Grothendieck group K₀(A), for any star ring | proved | `Proj.Rel` setoid, `AddCommMonoid (VMon A)`, `K0`, `ofElem_rel_iff` (`lean/CCM/NCG/ProjMonoid.lean`) | — |
| K₀(A_F) ≅ ℤ³ with basis [e₁], [e₂], [f₃] (the group statement of CCM Prop 2.29), and V(A_F) ≅ ℕ³. The pairing descends to K₀, where Cor 2.31 holds, and equals the operator pairing on projections of A_F itself. The operator pairing on M_k(A_F) for k ≥ 2 is not built | proved | `coordsVEquiv`, `coordsK0Equiv`, `K0basis_apply`, `pairingK0_level1`, `jointly_nondegenerate_K0`, `stab_witness`, `class_witness`, `radical_K0`, `radicals_K0` (`lean/CCM/NCG/K0AF.lean`) | — |
| V(M_n(D)) ≅ ℕ for D = ℂ, ℍ; V(A × B) ≅ V(A) × V(B); V(M₂(ℍ) ⊕ M₄(ℂ)) ≅ ℕ²; V(A_PS) ≅ ℕ³ | proved | `rankVEquiv`, `cplus_level1_classes`, `prodVEquiv`, `rankDEquiv`, `VACCEquiv`, `VAPSEquiv` (`lean/CCM/NCG/K0PatiSalam.lean`) | — |

### Moduli and orientability

| claim | status | Lean | test |
|---|---|---|---|
| D(Y) and D(Y′) are equivalent under a unitary commuting with π, π°, γ and J iff \|Y_i\| = \|Y′_i\| for all five couplings. So one generation has five real moduli and no physical phase. Dropping π from the condition breaks this (`moduli_need_algebra`) | proved | `diracY_equiv_iff`, `diracY_equiv_abs`, `norms_eq_of_intertwine`, `nodePhase_diracY`, `nodePhase_diracY_star`, `isTripleSym_nodePhase`, `rotY_removal`, `moduli_need_algebra` (`lean/CCM/NCG/Moduli.lean`) | — |
| The Krajewski diagram. Twelve nodes cover H_F, with grading sign, J-partner and left and right summand read off the operators. Every CCM Dirac operator is supported on five edges (Y_ν, Y_e, Y_u, Y_d, Y_R) and their J-mirrors. The signed multiplicity matrix μ is [[0,−1,−2],[1,0,1],[2,−1,0]]; the pairing matrix is W μ W with W = diag(1,2,1), not μ itself | proved | `sum_nodes`, `nodePhase_eq_sum`, `gammaMixGen_nodeP`, `gammaMixGen_nodePbar`, `swapJ_nodeP`, `bimodL_nodeP`, `bimodR_nodeP`, `krajMult_eq`, `krajMult_antisymm`, `krajMult_radical`, `pairMat_eq_weighted`, `krajMult_ne_pairMat`, `diracY_nodeP_0` … `diracY_nodeP_5`, `diracY_nodePbar`, `edges_of_isCCMDirac` (`lean/CCM/NCG/Krajewski.lean`) | — |
| F is not orientable: the grading is not in the span of the π(a) π°(b), because ν_R and ν̄_R have the same bimodule type and opposite grading. With the sign on ν̄_R flipped, the grading is in the span, by an explicit 8-term cycle | proved | `not_isOrientable0_gammaMixGen`, `bimodLR_vNuR`, `bimodLR_wNuRbar`, `gammaMixGen_vNuR`, `gammaMixGen_wNuRbar`, `isOrientable0_gammaFlip`, `gammaFlip_eq` (`lean/CCM/NCG/Orientability.lean`) | — |

### Charges and the gauge group

| claim | status | Lean | test |
|---|---|---|---|
| On the U(1) direction (iα, 0, iβ·1₃), the trace of π vanishes iff β = −α/3. The generator then acts on lepton-L, quark-L, ν_R, e_R, u_R, d_R with charges proportional to (−1, 1/3, 0, −2, 4/3, −2/3), the Standard Model hypercharges, and only for that β | proved | `traceH_eq`, `unimodular_iff`, `adGen_u1_nodeP`, `adGen_u1_nodePbar`, `adGen_nodeP`, `adGen_nodePbar`, `charges_prop_hyp_iff` (`lean/CCM/NCG/Hypercharge.lean`) | — |
| One element of 𝔰𝔲(A_F) gives every particle its Standard Model electric charge (ν 0, e −1, u 2/3, d −1/3; antiparticles negative), and Q = T₃ + Y/2. If a Dirac coupling is nonzero, the directions of 𝔰𝔲(A_F) commuting with D(Y) are this one and colour. With the Majorana term alone, nothing is broken | proved | `elCharge_eq`, `adGen_qGen_entry`, `adGen_qGen_entryBar`, `commute_adGen_qGen_diracY`, `unbroken_iff`, `quat_of_commute`, `commute_adGen_colour_diracY`, `t3_j_not_diagonal`, `unbroken_majorana_only`, `hypercharge_broken` (`lean/CCM/NCG/ElectricCharge.lean`) | — |
| SU(A_F) = {u ∈ U(A_F) : det π(u) = 1} fits in 1 → μ₃ → U(1) × SU(2) × SU(3) → SU(A_F) → μ₄ → 1. This is CCM's sequence at one generation (μ₁₂ at three) | proved | `det_mulLeft_matrix`, `detH_eq`, `detH_unitary`, `SUAF`, `mem_SUAF_iff`, `chiSU_surjective`, `mem_ker_phi`, `kerPhiEquiv`, `range_phi`, `ker_chiSU`, `not_mem_SUAF_twelfth`, `orderOf_chiF_I` (`lean/CCM/NCG/GaugeGroup.lean`) | — |
| Ad(u) = π(u) π°(u*) has kernel {1, −1}. Pulled back to U(1) × SU(2) × SU(3) the kernel is ℤ/6, so (U(1) × SU(2) × SU(3))/ℤ₆ acts faithfully on H_F, with colour entering as the conjugate. Ad(SU(A_F)) also contains elements outside that group (`I11_not_SM`) | proved | `AdH`, `AdH_apply`, `scalar_of_conj_id`, `mem_ker_AdH`, `chiF_of_mem_ker_AdH`, `mem_ker_AdH_phi`, `kerAdPhiEquiv`, `SMfaithful`, `yExp_eq`, `AdH_phi_u1_entry`, `AdH_phi_su2`, `AdH_phi_su3`, `g_W3`, `baryonPhase_not_unimodular`, `I11_not_SM` (`lean/CCM/NCG/GaugeAction.lean`) | — |
| If a Dirac coupling is nonzero, Ad(u) commutes with D(Y) iff u = (λ, q, m) has q = ι(λ), where ι : ℂ ↪ ℍ. This stabiliser is U(1) × U(3). Its photon and colour part acts on H_F as (U(1) × SU(3))/ℤ₆. With the Majorana term alone, every u commutes | proved | `iotaC`, `quatM2_iotaC`, `GaugeStab`, `mem_gaugeStab_of`, `mem_gaugeStab_iff`, `gaugeStab_majorana`, `gaugeStabEquiv`, `gaugeStab_inf_SUAF`, `psi`, `range_psi`, `kerPsiEquiv`, `kerAdPsiEquiv`, `ker_AdH_phi_le`, `qExp_eq`, `AdH_psi_entry`, `hypercharge_not_gaugeStab`, `su2j_not_gaugeStab`, `gaugeStab_not_tripleSym`, `leptonSign_not_Ad` (`lean/CCM/NCG/GaugeStabiliser.lean`) | — |

### Symmetries

| claim | status | Lean | test |
|---|---|---|---|
| The unitaries commuting with π, π°, γ and J are exactly the node phases, a 6-torus. Those fixing a generic D(Y) form U(1) × ℤ/2. The condition on γ is needed, and only at ν_R | proved | `sum_entries`, `projP_eq`, `comm_projP`, `lineP`, `lineA`, `coeff_doublet`, `coeff_colour`, `coeff_eq_node`, `isTripleSym_iff`, `nodePhase_injective`, `TripleSymGroup`, `tripleSymEquiv`, `tripleStab_iff`, `TripleStab`, `tripleStabEquiv`, `nuRSwap_witness`, `isoSwap_not_nodePhase` (`lean/CCM/NCG/SymmetryTorus.lean`) | — |
| With all five couplings nonzero, a symmetry fixing D(Y) acts by one sign on the leptons and one phase on the quarks. With Y_R = 0 the lepton phase i also fixes D(Y) | proved | `rotY_eq_self_iff`, `stabiliser_lines`, `stab_needs_majorana`, `swapJ_vNuR`, `bimodL_aJ_wNuL`, `bimodL_aJ_wUL` (`lean/CCM/NCG/Stabiliser.lean`) | — |
| The central colour direction i·1₃ splits as ¾·i·1₄ + ¼·i·diag(−3,1,1,1), the second term being 3(B−L). B−L has carrier trace 0, is not in A_F, and is removed by order one | proved | `colourMat_centralColour_split`, `frob_shares`, `traceCC_bMinusL`, `traceCC_scalar`, `traceT_centralColour_split`, `bMinusL_not_mem_AF`, `not_isOrderOnePSOn_bMinusL` (`lean/CCM/Fuzzy/BMinusL.lean`) | — |

### Thermal states

| claim | status | Lean | test |
|---|---|---|---|
| For positive-definite trace-one ρ and σ, the Umegaki relative entropy S(ρ‖σ) is nonnegative, and it is zero iff ρ = σ | proved | `umegaki_nonneg`, `umegaki_eq_zero_iff` | — |
| For an invertible trace-one ρ, the only trace-one F satisfying the KMS condition for ρ's modular twist is ρ. Among positive-definite trace-one states, the Gibbs state is the unique minimiser of the free energy | proved | `kms_unique`, `freeEnergy_eq_iff_gibbs` | `test_gibbs_isEpsKMSOn_zero`, `test_freeEnergy_le_of_state_and_eq_iff_gibbs` |

### The minimal twist (Martinetti)

| claim | status | Lean | test |
|---|---|---|---|
| On V ⊗ M_N ⊗ H_F, the minimal twist by T = γ_B ⊗ 1 ⊗ T_F is expandable: a self-adjoint R with R² = 1 commutes with the algebra and anticommutes with T | proved | `carrier_expandable`, `Rcar_conjTranspose`, `Rcar_mul_self`, `commute_piC_Tcar`, `carrier_trace_test`, `carrier_idx_zero`, `tF_eq_grade` (`lean/CCM/Fuzzy/MinimalTwist.lean`) | — |
| On H_F alone the same twist is not expandable | proved | `not_expandable_HF`, `trace_piF_mul_TFm`, `trace_piF_pLam_TFm`, `idx_HF_pLam` | — |
| B−L and j_R are not in the twisted algebra of V ⊗ M_N ⊗ H_F, for any twist γ_B ⊗ T₁ with T₁² = 1. On H_F alone this depends on the twist: B−L is out for T_F and γ and in for the particle/antiparticle twist; j_R is out for every diagonal twist | proved | `BL_not_mem_carrier`, `jR_not_mem_carrier`, `BL_jR_not_mem_Tcar`, `BL_not_mem_HF_TF`, `BL_not_mem_HF_grade`, `BL_mem_HF_TPA`, `jR_not_mem_diagTwist` | — |
| A formula for the twisted one-forms a[D_B, b]_σ. As a consequence, no finite sum of them is a field Σ γ^μ ⊗ (F_μ ⊗ (B−L) + Z_μ) with some F_μ ≠ 0 and Z_μ algebra-valued | proved | `oneForm_DB`, `twComm_DB`, `coeff_unique`, `twisted_fluct_no_BL`, `oneForm_diag` | — |

## The fuzzy (0,4) × F product

### Both forms

| claim | status | Lean | test |
|---|---|---|---|
| The product is an even real triple of KO-dimension 2 satisfying order zero and order one, for every N, L and θ | proved | `fuzzyModel`, `fuzzyData_signs`, `fuzzy_orderOne`, `fuzzy_J_opposite`; witness `base_orderOne_needs_opposite` | `test_fuzzy_product_is_real_even_KO2_with_order_one` |
| Inner fluctuations preserve KO-dimension 2 and order one | proved | `fuzzyFluct`, `fuzzyFluct_orderOne` | `test_product_action_gauge_invariant_order_one_and_witness` |
| Tr D_A⁴ = 4 (Laplacian² + Yang–Mills + Higgs kinetic), exactly | proved | `trace_four_norms` | `test_yang_mills_sector_identity` |
| The form ⟨Jξ, D_A η⟩ is antisymmetric. At the vacuum Higgs its value on two +1 eigenvectors of the grading is an entry of D_F, so it is not identically zero | proved | `RealEvenData.form_symm`, `chiral_witness` | `test_chiral_action_after_fluctuation` |
| The product satisfies order one iff D_F does | proved | `product_orderOne_iff`, `product_orderOne_fails_majoranaLH` | `test_fuzzy_product_is_real_even_KO2_with_order_one` |
| Gauge and Higgs covariance hold for every *-subalgebra S of the carrier with [∇⁰_μ, S] ⊆ S | proved | `gauge_covariance_sub`, `higgs_covariance_sub` | — |
| The Yang–Mills term, Tr D⁴ and Tr D² are gauge invariant | proved | `ym_gauge_invariant`, `trace_four_conj`, `trace_two_conj` | `test_gauge_covariance_of_the_carrier` |
| For anti-Hermitian X in the carrier algebra, exp X is a unitary in the carrier algebra | proved | `exp_mem_starSub`, `exp_unitary_of_skew`; `exp_gauge_unitary_complex` (complex carrier), `exp_gauge_unitary` (real carrier) | `test_gauge_covariance_of_the_carrier`, `test_product_action_gauge_invariant_order_one_and_witness` |
| The action is invariant under ∇_μ ↦ Σ R_μν ∇_ν for RᵀR = 1, and not for general R | proved | `action_rot`, `action_neg`, `rot_conjTranspose`; witness `rot_scale_witness` | `test_action_o4_symmetry_and_vacuum_factorisation` |
| At A = H = 0, θ enters the base action only through Tr D_F², as a shift of g by 2 Tr D_F²/d_F | proved | `action_factor`, `vac_action_factor` | `test_action_o4_symmetry_and_vacuum_factorisation` |
| At fixed N the partition function is finite and smooth in g, so there is no phase transition | open | — | — |

### The complex form M_N(ℂ) ⊗ A_F

| claim | status | Lean | test |
|---|---|---|---|
| Gauge transformations keep A in the complex gauge carrier and H in the complex Higgs carrier | proved | `vac_gauge_covariance`, `vac_higgs_covariance`, `vac_DA_gauge_covariance` | `test_gauge_covariance_of_the_carrier` |
| The gauge algebra has dimension 15N², and 14N² with Tr_{H_F} A = 0. The physical space {A + JAJ⁻¹} has dimension 15N² − 1 for N ≥ 1, and 14N² with the trace condition | proved | `CCM.Fuzzy.finrank_skewFiber`, `finrank_skewFiberU`, `finrank_phys_skewFiber`, `finrank_phys_skewFiberU` (via `finrank_piFSpan` = 15, `finrank_fiberAlg` = 15N², `finrank_fiberAlgU` = 14N², `finrank_skew_of_star_closed`, `phys_kernel`, `fibre_Jodd`) | `test_real_form_carrier_and_unimodular_cut` (N = 1), `test_product_action_gauge_invariant_order_one_and_witness` (59 at N = 2) |
| The physical space is the direct sum of {A + JAJ⁻¹ : Tr_{H_F} A = 0} and ad(u(N)) ⊗ 1, of dimensions 14N² and N² − 1. So a traceless A with a separate L describes the same space as an unrestricted A | proved | `CCM.Fuzzy.format2_convention` (the sum), `format2_disjoint` (no overlap), `finrank_phys_skewFiberU` = 14N², `finrank_adSub` = N² − 1 (via `physMap_pM_one`: L ⊗ 1 + J(L ⊗ 1)J⁻¹ = ad(L) ⊗ 1 for anti-Hermitian L) | `test_product_record_defines_D_A` |
| The Higgs carrier has real dimension 8N² when an up-type and a down-type Dirac coupling are nonzero | proved | `CCM.Fuzzy.finrank_hermHiggs` (via `finrank_oneFormSpan` = 8, `omegaC_injective`, `higgsAlg_eq_range`, `finrank_herm_of_star_closed`) | `test_product_action_gauge_invariant_order_one_and_witness` (32 at N = 2) |
| A saved record (`ccm-fuzzy-record/2`) defines D_A and round-trips | measured | the operator of `vac_DA_gauge_covariance` | `test_product_record_defines_D_A` |

### The real form M_N(ℝ) ⊗ A_F

| claim | status | Lean | test |
|---|---|---|---|
| Order zero, order one and the opposite action by J hold for the real form | proved | `real_orderZero`, `real_orderOne`, `real_J_opposite` | `test_real_form_carrier_and_unimodular_cut` |
| The gauge algebra u(N) ⊕ sp(N) ⊕ u(3N) has dimension 12N² + N, and A ↦ A + JAJ⁻¹ is injective on it | proved | `finrank_skewReal`, `finrank_skew_matrix_AF`, `phys_injective`, `finrank_phys_skewReal` | `test_real_form_carrier_and_unimodular_cut` |
| The condition Tr_{H_F} A = 0 removes N² dimensions, leaving 11N² + N | proved | `finrank_skewRealU`, `finrank_phys_skewRealU` | `test_real_form_carrier_and_unimodular_cut` |
| At N = 1 the gauge algebra has the Standard Model dimension, 13, or 12 with the trace condition. This concerns the algebra only; at N = 1 the one-forms have no gauge part (`oneA_N1`) | proved | `finrank_skewReal`, `finrank_skewRealU` at N = 1 | `test_real_form_carrier_and_unimodular_cut` |
| The trace part of A splits as so(N), which is a shift of L, plus i·Sym(N). The record's coordinates (L, M) with Re τ(M) = 0 are injective and reach every ∇ | proved | `vacNab_eq_physMap`, `tau_scal`, `recNab_injective`, `recNab_surjective` | `test_real_record_round_trip` (ranks 50 → 47 at N = 2) |
| At N = 2 the condition Tr_{H_F} A = 0 is not gauge invariant | proved | `unimodular_not_gauge_invariant`, `real_unimodular_not_gauge_invariant`; record picture Y ↦ VYV*: `tau_condY`, `tau_conj_condY` | — |
| The condition Tr_H A = 0 is gauge invariant, is not automatic, and agrees with Tr_{H_F} A = 0 at N = 1 | proved | `trace_gauge_invariant`, `trace_psi`, `trace_psi_centralColour`, `trF_one_eq_zero_iff`, `unimodular_gauge_invariant_one` | — |
| The gauge parts of real one-forms lie in M_N(ℝ) ⊗ π_F(A_F) | proved | `oneA_real_mem` | — |
| They span it when some c[L_μ, n₀] = 1. This has a witness at N = 2, and at N = 1 the gauge part is zero | proved | `realAlg_le_span_oneA`, `oneA_N1`, `exists_unit_commutator_two` | — |
| Gauge transformations keep A in the real gauge carrier and H in the real Higgs carrier | proved | `real_gauge_covariance`, `real_higgs_covariance`, `real_DA_gauge_covariance` | — |
| π_F(a)[D(Y), π_F(b)] = Ω(P₁, P₂) with P₁ = λ_a(q_b − λ_b) and P₂ = −q_a(q_b − λ_b) | proved | `oneForm_F` | `test_real_higgs_doublet_coordinates` |
| φ ↦ H(φ), for φ ∈ M_N(ℝ) ⊗ ℍ, maps onto the Hermitian part of the real Higgs carrier | proved | `higgsPhi_mem`, `higgsPhi_conjTranspose`, `exists_higgsPhi` | `test_real_higgs_doublet_coordinates` |
| That map is injective when a Dirac coupling is nonzero, so φ gives 4N² exact coordinates | proved | `higgsPhi_injective`, `higgsPhi_model` | `test_real_higgs_doublet_coordinates` (rank 4 / 16) |
| The record `ccm-fuzzy-real-record/1` is a coordinate system for (∇, Φ), defines D_A and round-trips | proved (coordinates); measured (round trip) | the operator of `real_DA_gauge_covariance` with H = H(φ) | `test_real_record_round_trip` |
| Every real record decodes in Lean to an admissible configuration, with A_μ in the stated space and Tr_{H_F} A_μ = i·τ_μ. The generators and frame are proved equal to the model's | proved | `piTriples_eq`, `recM_mem`, `tau_recM`, `RealRecord.admissible`, `RealRecord.datum` (`RecordFrame.lean`, `RecordDecode.lean`) | verdicts `struct.membership.real` (N = 2, 3, 4) |
| On the ν_R lines ∇ acts as Y ↦ aY + Yaᴴ, with a the ℂ-component of the gauge field. So dim ker D_∇ ≥ 8 for N ≥ 1, and ≥ 8N when the a_μ are jointly diagonalisable | proved | `piF_col`, `piFo_col`, `physMap_psi_mulVec_nu`, `cliffD_nu_mulVec`, `finrank_ker_ge`, `eight_le_finrank_ker`, `eight_mul_le_finrank_ker` (`lean/CCM/Fuzzy/NuBlock.lean`) | — |
