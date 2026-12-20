"""Lean ↔ Python correspondence tests. Each test is named for the Lean declaration it checks.

The model runs on "ccm" = D(Y) ≅ ℝ¹⁰ (FiniteDim_Model_Construction §2e, §10b). The operator, Gibbs and
recurrence tests run on both "ccm" and the old T-only "mixed" space; "mixed" and "shipped" are
otherwise loaded only to guard earlier findings against regression.

Run:  cd Atlas && .venv/bin/python -m pytest spectral -q
(the two *_matches_formalization tests recompute the exact bases: ~20 s and ~30 s.)
"""
import sys

import numpy as np
import pytest
import torch

from spectral import admissible, recurrence, triple
from spectral.triple import DTYPE

BETA, ETA = 1.0, 0.25


@pytest.fixture(scope="module")
def data():
    return admissible.load("mixed")


@pytest.fixture(scope="module")
def shipped():
    return admissible.load("shipped")


@pytest.fixture(scope="module")
def ccm():
    return admissible.load("ccm")


@pytest.fixture(scope="module", params=["ccm", "mixed"])
def model(request):
    return triple.AdmissibleDirac(space=request.param)


@pytest.fixture(scope="module")
def ccm_authority():
    """Formalization/computations/ncg_ccm_dirac_space (the authority for D(Y); slow import)."""
    import contextlib
    import io
    sys.path.insert(0, str(admissible.COMPUTATIONS))
    with contextlib.redirect_stdout(io.StringIO()):
        import ncg_ccm_dirac_space as CC
    return CC


def _theta(model, seed, h_max=4.0):
    g = torch.Generator().manual_seed(seed)
    return recurrence.scaled_theta(model, torch.randn(model.dim, generator=g, dtype=DTYPE), h_max)


def _H(model, seed):
    return triple.hamiltonian(model(_theta(model, seed)))


# ---------------------------------------------------------------- the frozen basis

def test_basis_matches_formalization(data):
    """The cached basis is exactly what Formalization/computations produces (authority runs that way)."""
    fresh = admissible.build_from_formalization("mixed")
    assert np.array_equal(fresh["blocks"], data["blocks"])
    assert str(fresh["sha256"]) == str(data["sha256"])


@pytest.mark.parametrize("grading, expected", [("shipped", (48, 5, 5, 38)), ("mixed", (76, 5, 5, 66))])
def test_twisted_pairing_signature_N_S14(grading, expected):
    """N-S14: tr(EᵢEⱼ) is (+5, −5, 0:38) on the shipped space. Under Γm the neutral (+5, −5) part
    survives and only the radical grows, to 66 (measured 2026-10-03)."""
    w = np.linalg.eigvalsh(admissible.twisted_pairing(admissible.load(grading)["blocks"]).astype(float))
    assert (len(w), (w > 1e-8).sum(), (w < -1e-8).sum(), (abs(w) <= 1e-8).sum()) == expected


def test_offDiagonalDirac_all_witness_in_span(data):
    """The Lean witness majoranaLH_offDiag (formerly yukawaOffDiag; x ↦ e00·x·e00) lies in the admissible
    span. ⚠ It is the ν_L↔ν̄_L term, a NON-SM witness excluded by the full CCM conditions (build plan §2e)."""
    sys.path.insert(0, str(admissible.COMPUTATIONS))
    from ncg_twist_codimension import Lam, Rho, cz
    e00 = cz(4)
    e00[0, 0, 0] = 1
    W = (Lam(e00) @ Rho(e00)).astype(float).ravel()
    E = data["blocks"].reshape(len(data["blocks"]), -1).astype(float).T
    coeff, *_ = np.linalg.lstsq(E, W, rcond=None)
    assert np.abs(E @ coeff - W).max() < 1e-10
    # Vacuity witness: a left multiplication (the vacuous order-one candidate RealStructure.lean
    # left behind) is NOT in the span, since the twisted condition meets span(L ∪ R) in 0.
    left = Lam(e00).astype(float).ravel()
    coeff, *_ = np.linalg.lstsq(E, left, rcond=None)
    assert np.abs(E @ coeff - left).max() > 1e-3


def test_window_is_a_bimodule(data):
    """bimodLOpp (weak, left) and its colour mirror (right) commute: the CC double is a bimodule."""
    W = admissible.window_operators(data)
    nw = len(data["weak_L"])
    for a in W[:nw]:
        for b in W[nw:]:
            assert np.array_equal(a @ b, b @ a)


# ---------------------------------------------------------------- D(Y): the CCM space (§2e, §10b)

def test_ccm_basis_matches_formalization(ccm):
    """The frozen D(Y) basis is exactly what ncg_ccm_dirac_space produces."""
    fresh = admissible.build_ccm()
    assert np.array_equal(fresh["operators"], ccm["operators"])
    assert str(fresh["sha256"]) == str(ccm["sha256"])


def _support(X):
    """{(copy_out, i, j, copy_in, k, l)} of the complex entries a real 64×64 operator couples."""
    out = set()
    for p in range(32):
        for q in range(32):
            if abs(X[2 * p, 2 * q]) > 1e-12 or abs(X[2 * p + 1, 2 * q]) > 1e-12:
                (c1, r1), (c2, r2) = divmod(p, 16), divmod(q, 16)
                out.add((c1 + 1, *divmod(r1, 4), c2 + 1, *divmod(r2, 4)))
    return out


def test_ccm_dimension_is_ten_in_yukawa_coordinates(ccm):
    """D(Y) ≅ ℝ¹⁰: θ = (Y_ν, Y_u, Y_e, Y_d, Y_R), two real directions each.
    Copy-1 entry (r, c): r ∈ {↑L, ↓L, ↑R, ↓R}, c ∈ {lepton, colour 1–3}."""
    ops = ccm["operators"].astype(float)
    assert ops.shape == (10, 64, 64) and int(ccm["n_yukawa"]) == 8
    yukawa = {"ν": (0, 2, (0,)), "u": (0, 2, (1, 2, 3)), "e": (1, 3, (0,)), "d": (1, 3, (1, 2, 3))}
    for k, name in enumerate("ννuueedd"):
        L, R, cols = yukawa[name]
        want = {(1, a, c, 1, b, c) for c in cols for a, b in ((L, R), (R, L))}
        want |= {(2, c, a, 2, c, b) for c in cols for a, b in ((L, R), (R, L))}   # copy 2 = C A C
        assert _support(ops[k]) == want, name
    for k in (8, 9):                                     # ν_R (copy 1, (2,0)) ↔ ν̄_R (copy 2, (0,2))
        assert _support(ops[k]) == {(1, 2, 0, 2, 0, 2), (2, 0, 2, 1, 2, 0)}


def test_ccm_conditions_hold_on_DY(ccm, ccm_authority):
    """Every CCM condition (authority: ncg_ccm_dirac_space.check_full) on random D(θ). Vacuity witness:
    the old Lean witness majoranaLH_offDiag (ν_L ↔ ν̄_L) passes every condition EXCEPT CCM order-one
    (ν_L and ν̄_L both carry λ under ℂ_F; Lean: not_isOrderOneCCM_majoranaLH), and a random old-space
    D fails."""
    m = triple.AdmissibleDirac(ccm)
    for seed in range(3):
        D = m(_theta(m, seed)).numpy()
        assert all(ccm_authority.check_full(D).values())
    from ncg_twist_codimension import Lam, Rho, cz
    e00 = cz(4)
    e00[0, 0, 0] = 1
    Y = (Lam(e00) @ Rho(e00)).astype(float)
    z = np.zeros_like(Y)
    witness = ccm_authority.check_full(np.block([[z, Y], [Y.T, z]]))
    assert [k for k, ok in witness.items() if not ok] == ["order-one (CCM)"]
    old = triple.AdmissibleDirac(space="mixed")
    assert not all(ccm_authority.check_full(old(_theta(old, 0)).numpy()).values())


def test_ccm_quark_yukawas_colour_universal(ccm):
    """One complex Y_u and one Y_d for all three colours (colour-diagonal and colour-universal)."""
    ops = ccm["operators"].astype(float)
    def coupling(X, o, i):                               # complex entry, as in ncg_ccm_dirac_space
        p, q = 4 * o[0] + o[1], 4 * i[0] + i[1]
        return X[2 * p, 2 * q] + 1j * X[2 * p + 1, 2 * q]
    for k in (2, 3, 6, 7):                               # Y_u (↑L ↔ ↑R), Y_d (↓L ↔ ↓R)
        L, R = (0, 2) if k < 6 else (1, 3)
        vals = [coupling(ops[k], (L, c), (R, c)) for c in (1, 2, 3)]
        assert np.allclose(vals, vals[0]) and abs(vals[0]) > 0


def test_sector_projectors_match_formalization():
    """sector_projector (index arithmetic) equals the Lam/Rho construction of window_probe / Lean."""
    sys.path.insert(0, str(admissible.COMPUTATIONS))
    from ncg_twist_codimension import Lam, Rho
    def cz(M4):
        a = np.zeros((4, 4, 2), dtype=np.int64)
        a[..., 0] = M4.astype(np.int64)
        return a
    pL, pl = np.diag([1., 1, 0, 0]), np.diag([1., 0, 0, 0])
    z = np.zeros((32, 32))
    lh = np.block([[(Lam(cz(pL)) @ Rho(cz(pl))).astype(float), z], [z, (Rho(cz(pL)) @ Lam(cz(pl))).astype(float)]])
    assert np.array_equal(admissible.lh_lepton_projector(), lh)
    pc = np.eye(4) - pl
    q = np.block([[Rho(cz(pc)).astype(float), z], [z, Lam(cz(pc)).astype(float)]])
    assert np.array_equal(admissible.quark_projector(), q)


def test_lhLeptonSector_broken_on_DY(ccm, data):
    """The LH-lepton superselection sector of §10a is an artifact: no D(θ) on D(Y) commutes with P_LH
    (the Yukawas couple ν_L ↔ ν_R, e_L ↔ e_R). Vacuity witness: on the old mixed space every basis D does."""
    P = admissible.lh_lepton_projector()
    m = triple.AdmissibleDirac(ccm)
    D = m(_theta(m, 0)).numpy()
    assert np.linalg.norm(P @ D - D @ P) > 0.1
    assert all(np.abs(P @ D - D @ P).max() < 1e-12 for D in admissible.dirac_basis(data))


def test_quark_sector_central_for_the_ccm_triple(ccm):
    """§10b prediction 3, structural premise: P_q commutes with every D(Y) basis operator, π(A_F),
    π°(A_F), swapJ, Γm. Vacuity witness: P_q is not a scalar and does NOT commute with the tree window,
    nor is the LH-lepton projector central here."""
    P = admissible.quark_projector()
    G, J = admissible.grading_matrix(ccm), admissible.swapJ_matrix(ccm).astype(float)
    ops = list(admissible.dirac_basis(ccm)) + list(admissible.window_operators(ccm, "bimodule")) + [G, J]
    assert all(np.abs(P @ X - X @ P).max() < 1e-12 for X in ops)
    assert 0 < np.trace(P) < 64
    Pl = admissible.lh_lepton_projector()
    assert any(np.abs(Pl @ X - X @ Pl).max() > 1e-3 for X in admissible.dirac_basis(ccm))


def test_ccm_window_not_tree_window(ccm):
    """π(A_F) and the tree CC double are different algebras: neither span contains the other, and
    the tree window is not inside span(π ∪ π°) (§10b)."""
    rank = lambda S: np.linalg.matrix_rank(np.stack([x.astype(float).ravel() for x in S], 1))
    pi, bi, tree = (admissible.window_operators(ccm, k) for k in ("pi", "bimodule", "tree"))
    assert (rank(pi), rank(bi), rank(tree)) == (24, 47, 25)
    assert rank(np.concatenate([bi, tree])) > rank(bi) and rank(np.concatenate([tree, pi])) > rank(tree)
    assert all(np.array_equal(a @ b, b @ a) for a in ccm["pi"] for b in ccm["pi_opp"])  # bimodule


def test_plain_swap_pairing_vanishes_on_DY(ccm, data):
    """Measured 2026-10-03 (not pre-registered): ½ tr(J₀ D J₀ D′) ≡ 0 on D(Y), so the whole SM space
    lies in the radical of the plain-swap form. On the block spaces the same formula is twisted_pairing."""
    assert np.abs(admissible.pairing(ccm)).max() == 0
    assert np.array_equal(admissible.plain_swap_pairing(admissible.dirac_basis(data)),
                          admissible.twisted_pairing(data["blocks"]).astype(float))


def test_DY_gibbs_states_tracial_on_the_algebra(ccm):
    """M2 on D(Y), §10b: every D(Y) Gibbs state is tracial on π(A_F) = ℂ ⊕ ℍ ⊕ M₃(ℂ) (ℍ has only one
    state; colour universality makes τ colour-symmetric), so the TRIVIAL dynamics H = 0 meets the
    windowed KMS certificate exactly (KMS for trivial dynamics = tracial). Vacuity witness: the Gibbs
    state of a random symmetric H (not colour-symmetric) fails at H = 0."""
    m = triple.AdmissibleDirac(ccm)
    Z = torch.zeros(64, 64, dtype=DTYPE)
    for kind in ("pi", "bimodule", "tree"):
        W = torch.as_tensor(admissible.window_operators(ccm, kind), dtype=DTYPE)
        for seed in range(3):
            tau, _ = triple.gibbs(triple.hamiltonian(m(_theta(m, seed))), BETA)
            assert float(triple.kms_defect(tau, Z, BETA, W)) < 1e-14
    g = torch.Generator().manual_seed(0)
    R = torch.randn(64, 64, generator=g, dtype=DTYPE)
    rho, _ = triple.gibbs(R + R.T, BETA)
    assert float(triple.kms_defect(rho, Z, BETA, m.W)) > 1e-3


# ---------------------------------------------------------------- §10c: the fixed one-form window W₁

@pytest.fixture(scope="module")
def oneforms(ccm):
    from spectral import identify
    D0 = identify.reference_dirac(triple.AdmissibleDirac(ccm), 900).numpy()
    W1 = admissible.one_form_window(ccm, D0)
    return D0, W1, triple.AdmissibleDirac(ccm, window=W1)


def test_one_form_window_structure(ccm, oneforms):
    """W₁ = orthonormal basis of span(π(A_F) ∪ {a[D₀,b]}): 24 + 8 = 32, contains π(A_F), and is a
    fixed buffer (the student's θ never enters it, so there is nothing to shrink)."""
    D0, W1, m = oneforms
    G = np.einsum("iab,jab->ij", W1, W1)
    assert len(W1) == 32 and np.allclose(G, np.eye(32), atol=1e-12)
    pi = ccm["pi"].astype(float).reshape(24, -1)
    flat = W1.reshape(32, -1)
    assert np.abs(pi - (pi @ flat.T) @ flat).max() < 1e-10                       # π(A_F) ⊂ span W₁
    before = m.W.clone()
    m(_theta(m, 3))
    assert torch.equal(m.W, before)


def test_one_form_window_no_trace_trap(ccm, oneforms):
    """§10c check 2: τ* is NOT tracial on W₁, so H = 0 fails, and so does the π(A_F)-commuting H
    that passed π(A_F) with ε = 6e-17 (§10b). Vacuity: on π(A_F) alone H = 0 passes (F15)."""
    from spectral import identify
    _, W1, m = oneforms
    Z = torch.zeros(64, 64, dtype=DTYPE)
    H_c = triple.hamiltonian(m(torch.tensor([1., 0, 0.7, 0, 1., 0, 0.7, 0, 0, 0], dtype=DTYPE)))
    pi = torch.as_tensor(ccm["pi"], dtype=DTYPE)
    for ts in (101, 102, 103):
        _, _, tau, _ = identify.teacher(m, ts, BETA)
        assert float(triple.kms_defect(tau, Z, BETA, m.W)) > 1e-4
        assert float(triple.kms_defect(tau, H_c, BETA, m.W)) > 1e-4
        assert float(triple.kms_defect(tau, Z, BETA, pi)) < 1e-14


def test_one_form_window_local_rank_blind_is_P_q(oneforms):
    """§10c check 1 at teacher 101: rank ∂KMS/∂θ = 5 = rank ∂H − 1, the one blind dH ∝ P_q."""
    from spectral import identify
    _, _, m = oneforms
    th, _, tau, _ = identify.teacher(m, 101, BETA)
    JK = torch.autograd.functional.jacobian(
        lambda t: triple.kms_defect_matrix(tau, triple.hamiltonian(m(t)), BETA, m.W).reshape(-1), th)
    JH = torch.autograd.functional.jacobian(lambda t: triple.hamiltonian(m(t)).reshape(-1), th)
    rank = lambda J: int((torch.linalg.svdvals(J) > 1e-8 * torch.linalg.svdvals(J)[0]).sum())
    assert (rank(JK), rank(JH)) == (5, 6)
    _, s, Vh = torch.linalg.svd(JK)
    K = Vh[5:].T                                                                   # KMS kernel (5-dim)
    dH = JH @ K                                                                    # its image in H-space
    U, sv, _ = torch.linalg.svd(dH, full_matrices=False)
    blind = U[:, sv > 1e-8 * sv[0]]
    Pq = torch.as_tensor(admissible.quark_projector(), dtype=DTYPE).reshape(-1)
    assert blind.shape[1] == 1 and abs(float(blind[:, 0] @ Pq / Pq.norm())) > 1 - 1e-10


# θ_s: an exact second root of the W₁ KMS equations for teacher 101 (§10c post-hoc; cold start, 10⁴ Adam
# steps, L-BFGS polish). Y_ν = 0 exactly; Y_d ≈ 0 is the P_q shift.
THETA_SECOND_ROOT_101 = [-1.017941063706179e-15, 1.1058048024868936e-16, -0.31981051524559956,
                         1.5308251259078264e-06, -0.5434488362749389, -0.5775046041243851,
                         -1.2424782156840943e-14, 2.0616435594754366e-07, -0.9096678734449517,
                         -0.9149353507912772]


def test_one_form_KMS_has_a_second_root(oneforms):
    """§10c: windowed KMS on W₁ does NOT identify globally. θ_s meets it (ε < 1e-12) yet differs from
    the teacher mod P_q by 65%; the free-energy gap (umegaki mod P_q) separates it. Vacuity witness:
    a random θ does not meet the certificate."""
    from spectral import identify
    _, _, m = oneforms
    th, Hs, tau, log_tau = identify.teacher(m, 101, BETA)
    Hsp = triple.hamiltonian(m(torch.tensor(THETA_SECOND_ROOT_101, dtype=DTYPE)))
    assert float(triple.kms_defect(tau, Hsp, BETA, m.W)) < 1e-12
    Pq = torch.as_tensor(admissible.quark_projector(), dtype=DTYPE)
    e = (Hsp - Hs).reshape(-1)
    u = Pq.reshape(-1) / Pq.norm()
    assert float((e - u * (u @ e)).norm() / Hs.norm()) > 0.5
    assert identify.umegaki_mod(tau, log_tau, Hsp, Pq, BETA) > 1e-2
    assert float(triple.kms_defect(tau, triple.hamiltonian(m(_theta(m, 4))), BETA, m.W)) > 1e-6


def test_majorana_channel_invisible_to_one_forms_and_decisive(ccm, oneforms):
    """§10d. Structural half (Lean: commute_majoranaT_bimodLCCM, oneForm_diracCCM): the Majorana
    directions commute with π(A_F) and π°(A_F), and every W₁ operator has zero copy-crossing
    component. Decisive half: adding T̂ = |ν̄_R⟩⟨ν_R| + h.c. to W₁ makes the second root fail, while the
    teacher still passes. D₀ itself (which has a T-part) also kills it."""
    from spectral import identify
    D0, W1, m = oneforms
    T = admissible.dirac_basis(ccm)[8:10]
    for t in T:
        assert all(np.abs(t @ a - a @ t).max() == 0 for a in np.concatenate([ccm["pi"], ccm["pi_opp"]]))
    assert max(np.abs(w[:32, 32:]).max() + np.abs(w[32:, :32]).max() for w in W1) < 1e-12
    th, Hs, tau, _ = identify.teacher(m, 101, BETA)
    Hsp = triple.hamiltonian(m(torch.tensor(THETA_SECOND_ROOT_101, dtype=DTYPE)))
    for extra in (T[0], T[1], D0):
        W = torch.as_tensor(np.concatenate([W1, (extra / np.linalg.norm(extra))[None]]), dtype=DTYPE)
        assert float(triple.kms_defect(tau, Hsp, BETA, W)) > 1e-5
        assert float(triple.kms_defect(tau, Hs, BETA, W)) < 1e-14


@pytest.fixture(scope="module")
def pati_salam():
    return admissible.pati_salam_action().astype(float)


def test_pati_salam_window_flips_both_blind_spots(ccm, oneforms, pati_salam):
    """§10e predictions 1–3, structural and fast parts (Lean: bimodLPS_embedPS,
    not_commute_majoranaT_bimodLPS). A_PS = ℍ_L ⊕ ℍ_R ⊕ M₄(ℂ) contains π_CCM (the reduction). The
    Majorana directions and P_q both fail to commute with it, so teacher 101's second root fails on W_PS
    without T̂, and the trace trap stays closed. Vacuity witness: on π_CCM both commute (exactly 0)."""
    from spectral import identify
    D0, _, m = oneforms
    PS = pati_salam
    r = lambda S: np.linalg.matrix_rank(np.stack([x.ravel() for x in S], 1))
    assert r(PS) == 40 and r(np.concatenate([PS, ccm["pi"].astype(float)])) == 40
    T, Pq = admissible.dirac_basis(ccm)[8:10], admissible.quark_projector()
    assert max(np.abs(t @ a - a @ t).max() for t in T for a in PS) > 0.5
    assert max(np.abs(Pq @ a - a @ Pq).max() for a in PS) > 0.5
    assert max(np.abs(t @ a - a @ t).max() for t in list(T) + [Pq] for a in ccm["pi"].astype(float)) == 0
    W = torch.as_tensor(admissible.one_form_window(ccm, D0, algebra=PS), dtype=DTYPE)
    assert len(W) == 120
    th, Hs, tau, _ = identify.teacher(m, 101, BETA)
    Hsp = triple.hamiltonian(m(torch.tensor(THETA_SECOND_ROOT_101, dtype=DTYPE)))
    assert float(triple.kms_defect(tau, Hsp, BETA, W)) > 1e-3
    assert float(triple.kms_defect(tau, Hs, BETA, W)) < 1e-14
    assert float(triple.kms_defect(tau, torch.zeros(64, 64, dtype=DTYPE), BETA, W)) > 1e-3


def _colour_perm(colour):
    """Unitary permuting colours: copy-1 entry (r, c) → (r, σc); copy-2 entry (a, b) → (σa, b)."""
    U = np.zeros((64, 64))
    for i in range(4):
        for j in range(4):
            for off, (i2, j2) in ((0, (i, colour[j])), (16, (colour[i], j))):
                p, q = off + 4 * i + j, off + 4 * i2 + j2
                U[2 * q:2 * q + 2, 2 * p:2 * p + 2] = np.eye(2)
    return U


def test_plain_swap_form_complex_bilinear_and_not_colour_covariant(data, ccm):
    """§10f. (1) On the block space, B ↦ iB preserves it and reverses tr(BB′): the form is the real part
    of a complex-bilinear one, so its (5,5) is automatic ("complex rank 5"). (2) It is NOT colour-covariant:
    a colour permutation preserves J, Γm, the block space and D(Y), but not J₀, so not the form. The radical
    is therefore not a gauge-invariant subspace. Vacuity witness: J and the space ARE covariant."""
    E = data["blocks"].astype(float)
    Mi = np.kron(np.eye(16), np.array([[0., -1.], [1., 0.]]))
    flat = np.stack([e.ravel() for e in E], 1)
    for e in E[:12]:
        x = (Mi @ e).ravel()
        assert np.linalg.norm(flat @ np.linalg.lstsq(flat, x, rcond=None)[0] - x) < 1e-8
        for f in E[:12]:
            assert abs(np.trace(Mi @ e @ Mi @ f) + np.trace(e @ f)) < 1e-9
    U = _colour_perm([0, 2, 1, 3])
    J, G = admissible.swapJ_matrix(ccm).astype(float), admissible.grading_matrix(ccm)
    Z = np.zeros((32, 32))
    J0 = np.block([[Z, np.eye(32)], [np.eye(32), Z]])
    assert np.allclose(U @ J @ U.T, J) and np.allclose(U @ G @ U.T, G) and not np.allclose(U @ J0 @ U.T, J0)
    D = np.stack([np.block([[Z, e], [e.T, Z]]) for e in E])
    UD = np.stack([U @ X @ U.T for X in D])
    fl = np.stack([x.ravel() for x in D], 1)
    assert all(np.linalg.norm(fl @ np.linalg.lstsq(fl, x.ravel(), rcond=None)[0] - x.ravel()) < 1e-8 for x in UD)
    form = lambda A: 0.5 * (J0 @ A @ J0).reshape(len(A), -1) @ np.transpose(A, (0, 2, 1)).reshape(len(A), -1).T
    assert np.abs(form(UD) - form(D)).max() > 1.0


def test_DY_null_term_by_term_and_swapJ_form_definite(ccm):
    """§10f check 3: D(Y)'s nullity is not a cancellation. Each of the four block terms of tr(J₀XJ₀Y)
    vanishes separately (index mismatch). With Lean's swapJ the form is ½ tr(XY): positive definite."""
    DY = admissible.dirac_basis(ccm)
    for f in (lambda X, Y: X[32:, 32:] @ Y[:32, :32], lambda X, Y: X[:32, :32] @ Y[32:, 32:],
              lambda X, Y: X[:32, 32:] @ Y[:32, 32:], lambda X, Y: X[32:, :32] @ Y[32:, :32]):
        assert max(abs(np.trace(f(X, Y))) for X in DY for Y in DY) == 0
    J = admissible.swapJ_matrix(ccm).astype(float)
    GJ = np.array([[0.5 * np.trace(J @ X @ J @ Y) for Y in DY] for X in DY])
    assert np.linalg.eigvalsh(GJ).min() > 0.5


# θ of the §10e spurious local minimum (teacher 101 / init 0 on W_PS): ε = 1.2e-2, gradient 1.3e-20, Y_d = 0.
THETA_STUCK_101_PS = [0.7124018129559487, -0.6241995224453709, 0.22012707844584206, 0.05565188161458644,
                      -0.5839290148876028, -0.6217156609611136, -4.99612783007621e-13, 3.344955451922919e-12,
                      0.14920306306953, 0.021638534820814768]


def test_matrix_eeb_certificate_on_W_PS(ccm, oneforms, pati_salam):
    """§10g, teacher 101. (1) Orientation: β C(H*) ⪰ D_op(A‖B) at the teacher (Araki–Sewell, matrix form,
    an LMI because τ is data), violated at 0.8·H*. (2) It rejects every candidate found: the W₁ second root
    and the W_PS stuck point. (3) But it does NOT certify uniqueness: the directions v ⊥ 1 with stationarity,
    C_K(v) = 0 and zero cross block form a 3-dim open set (energy shifts commuting with H*). Vacuity witness
    for (1): the opposite orientation D_op(B‖A) fails at the teacher."""
    from spectral import certificate as C, identify
    D0, _, m = oneforms
    W = admissible.one_form_window(ccm, D0, algebra=pati_salam)
    th, Hs, tau, _ = identify.teacher(m, 101, BETA)
    Hs, tau = Hs.numpy(), tau.numpy()
    A, B, Dop = C.eeb_matrices(tau, W)
    lmi = lambda H: np.linalg.eigvalsh(C.C_of(H, tau, W) - Dop).min()
    assert lmi(Hs) > -1e-12 and lmi(0.8 * Hs) < -1e-4
    assert np.linalg.eigvalsh(C.C_of(Hs, tau, W) - C.d_op(B, A)).min() < -1e-3
    for theta in (THETA_SECOND_ROOT_101, THETA_STUCK_101_PS):
        assert lmi(triple.hamiltonian(m(torch.tensor(theta, dtype=DTYPE))).numpy()) < -1e-3
    _, gens, _ = C.variable_space(admissible.dirac_basis(ccm))
    one = np.eye(64) / 8.0
    rest = C.span_basis_of(np.stack([g - np.sum(g * one) * one for g in gens[:-1]]))
    assert len(rest) == 6                                                  # L is 7-dim and contains 1
    Qs = np.stack([a @ tau - tau @ a for a in W])
    _, sv, Vh = np.linalg.svd(np.stack([np.einsum("wab,ba->w", Qs, q) for q in rest], 1))
    V = np.tensordot(Vh[int((sv > 1e-9 * sv[0]).sum()):], rest, 1)
    w, U = np.linalg.eigh(C.C_of(Hs, tau, W) - Dop)
    k = np.abs(w) <= 1e-9 * np.abs(w).max()
    K, Kp = U[:, k], U[:, ~k]
    Cv = np.stack([C.C_of(v, tau, W) for v in V])
    block = lambda c: np.concatenate([(K.T @ c @ K).ravel(), (K.T @ c @ Kp).ravel()])
    s = np.linalg.svd(np.stack([block(c) for c in Cv], 1), compute_uv=False)
    assert (len(V), int(k.sum())) == (5, 56) and int((s < 1e-10 * s[0]).sum()) == 3


def test_continuation_path_is_the_recurrence_gibbs_path(ccm):
    """§10h: the data's β-path τ_s = τ^s/Tr τ^s, built from the data state alone, is gibbs(H*, sβ), and it
    is the v1 recurrence's trajectory from L₀ = 0 driven by the data's own log (H := −log τ / β), so
    s_t = 1 − (1−η)^t. Vacuity witness: the student-only anneal (τ fixed, twist at sβ) is NOT KMS at H*."""
    from spectral import identify
    m = triple.AdmissibleDirac(ccm)
    th, Hs, tau, _ = identify.teacher(m, 102, BETA)
    path = identify.continuation_path(tau, eta=0.1, stages=20)
    for s, tau_s in path[::5] + [path[-1]]:
        assert torch.allclose(tau_s, triple.gibbs(Hs, s * BETA)[0], atol=1e-12)
    L = torch.zeros_like(tau)
    H_data = -identify.data_log(tau) / BETA
    for t in range(1, 6):
        L = recurrence.step(L, H_data, BETA, 0.1)
        assert torch.allclose(recurrence.normalized_state(L)[0], path[t - 1][1], atol=1e-12)
    W = torch.as_tensor(admissible.window_operators(ccm, "bimodule"), dtype=DTYPE)
    assert float(triple.kms_defect(tau, Hs, 0.5 * BETA, W)) > 1e-4


# ---------------------------------------------------------------- §11 G1: fuzzy (0,4) × F

@pytest.fixture(scope="module")
def fz(ccm):
    from spectral import fuzzy
    P = fuzzy.FuzzyProduct(N=2, data=ccm)
    gen = torch.Generator().manual_seed(0)
    theta = _theta(triple.AdmissibleDirac(ccm), 0)
    Ls = [P.random_L(gen) for _ in range(4)]
    return fuzzy, P, gen, theta.detach(), Ls


def test_fuzzy_product_is_real_even_KO2_with_order_one(fz):
    """§11 P1: D = Σγ^μ⊗ad(L_μ)⊗1 + γ_B⊗1⊗D(θ) is self-adjoint, odd, KO (ε, ε′, ε″) = (−1, 1, −1), and satisfies
    order-zero and order-one for A = M_N(ℂ) ⊗ A_F. Vacuity witness: with the non-SM ν_L↔ν̄_L operator in place of
    D(θ), order-one fails."""
    fuzzy, P, gen, theta, Ls = fz
    D, U, G = P.dirac(Ls, theta), P.U, P.G
    assert torch.allclose(D, D.conj().T) and torch.allclose(G @ D, -D @ G)
    assert torch.allclose(U @ U.conj(), -torch.eye(len(U), dtype=fuzzy.CT))
    assert torch.allclose(U @ D.conj(), D @ U) and torch.allclose(U @ G.conj(), -G @ U)
    def worst(Dop):
        z = o = 0.0
        for _ in range(3):
            a, b = P.full(P.random_algebra(gen)), P.full(P.random_algebra(gen))
            bo = P.J_conj(b)
            z = max(z, float((a @ bo - bo @ a).abs().max()))
            c = Dop @ a - a @ Dop
            o = max(o, float((c @ bo - bo @ c).abs().max()))
        return z, o
    z, o = worst(D)
    assert z < 1e-12 and o < 1e-10
    sys.path.insert(0, str(admissible.COMPUTATIONS))
    from ncg_twist_codimension import Lam, Rho, cz
    e00 = cz(4)
    e00[0, 0, 0] = 1
    Y = (Lam(e00) @ Rho(e00)).astype(float)
    Zr = np.zeros_like(Y)
    Dw = torch.as_tensor(fuzzy.to_complex_linear(np.block([[Zr, Y], [Y.T, Zr]])), dtype=fuzzy.CT)
    bad = P.dirac_fluct([torch.kron(P.ad(l), P.IF) for l in Ls], torch.kron(P.IM, Dw))
    assert worst(bad)[1] > 1.0


def test_fuzzy_one_forms_are_gauge_fields_and_higgs(fz):
    """§11 P2: a[D, b] has only γ^μ and γ_B Clifford components; the γ^μ part lies in L(M_N) ⊗ π_F(A_F) (the
    gauge-kinetic carrier) and the γ_B part in L(M_N) ⊗ Ω¹_{D_F} (an M_N-valued Higgs). At N = 2 the carrier has 60
    real dims per μ, and the physical A + JAJ⁻¹ has 59 (the central u(1) cancels against its J-image)."""
    import itertools
    fuzzy, P, gen, theta, Ls = fz
    D = P.dirac(Ls, theta)
    a, b = P.full(P.random_algebra(gen)), P.full(P.random_algebra(gen))
    n = 4 * 32
    W = (a @ (D @ b - b @ D)).reshape(4, n, 4, n)
    comps = {}
    for r in range(5):
        for S in itertools.combinations(range(4), r):
            M = torch.eye(4, dtype=fuzzy.CT)
            for i in S:
                M = M @ P.gamma[i]
            comps[S] = torch.einsum("ab,apbq->pq", M.conj(), W) / 4
    assert max(float(c.norm()) for S, c in comps.items() if len(S) not in (1, 4)) < 1e-10
    carrier = P.carrier_basis()
    assert max(fuzzy.in_span(comps[(mu,)], carrier) for mu in range(4)) < 1e-10
    DF = P.D_F(theta)
    om = torch.stack([P.piF[i] @ (DF @ P.piF[j] - P.piF[j] @ DF) for i in range(24) for j in range(24)])
    higgs = torch.stack([torch.kron(P.L(m), w) for m in _matrix_units(P) for w in om])
    assert fuzzy.in_span(comps[(0, 1, 2, 3)], higgs) < 1e-10
    anti = torch.stack([0.5 * (x - x.conj().T) for x in carrier])
    assert fuzzy.real_dim(anti) == 60
    assert fuzzy.real_dim(torch.stack([x + P.J_conj(x, P.U_MF) for x in anti])) == 59


def _matrix_units(P):
    out = []
    for i in range(P.N):
        for j in range(P.N):
            for u in (1, 1j):
                m = torch.zeros(P.N, P.N, dtype=torch.complex128)
                m[i, j] = u
                out.append(m)
    return out


def test_yang_mills_sector_identity(fz):
    """§11 P3, exact: for any anti-Hermitian ∇_μ and Hermitian Φ, Tr D_A⁴ = 4[Tr(−Σ∇²+Φ²)² + Σ‖[∇_μ,∇_ν]‖² +
    Σ‖[∇_μ,Φ]‖²] and Tr D_A² = 4 Tr(−Σ∇²+Φ²). Vacuity witness: the Yang–Mills term is > 0 for generic fields."""
    fuzzy, P, gen, theta, Ls = fz
    A = [P.random_gauge_field(gen) for _ in range(4)]
    nab = [P.covariant(Ls[mu], A[mu]) for mu in range(4)]
    Phi = torch.kron(P.IM, P.D_F(theta))
    D = P.dirac_fluct(nab, Phi)
    lap, ym, hk = P.sector_terms(nab, Phi)
    t4 = float(P.spectral_action(D))
    assert abs(t4 - 4 * float(lap + ym + hk)) / t4 < 1e-12 and float(ym) > 1e-3
    t2 = float(torch.trace(D @ D).real)
    assert abs(t2 - 4 * float(torch.trace(-sum(x @ x for x in nab) + Phi @ Phi).real)) / t2 < 1e-12


def test_gauge_covariance_of_the_carrier(fz):
    """§11 P4: under U = u·JuJ⁻¹ (u ∈ exp π(A)), ∇_μ − ad(L_μ) stays in {A + JAJ⁻¹ : A in the carrier} and the
    Yang–Mills term is invariant."""
    fuzzy, P, gen, theta, Ls = fz
    nab = [P.covariant(Ls[mu], P.random_gauge_field(gen)) for mu in range(4)]
    u = torch.linalg.matrix_exp(P.random_gauge_field(gen))
    Um = u @ P.J_conj(u, P.U_MF)
    nab2 = [Um @ x @ Um.conj().T for x in nab]
    anti = torch.stack([0.5 * (x - x.conj().T) for x in P.carrier_basis()])
    phys = torch.stack([x + P.J_conj(x, P.U_MF) for x in anti])
    assert max(fuzzy.in_span(nab2[mu] - torch.kron(P.ad(Ls[mu]), P.IF), phys) for mu in range(4)) < 1e-10
    Phi = torch.kron(P.IM, P.D_F(theta))
    ym1, ym2 = P.sector_terms(nab, Phi)[1], P.sector_terms(nab2, Um @ Phi @ Um.conj().T)[1]
    assert abs(float(ym1 - ym2)) / float(ym1) < 1e-12


def test_chiral_action_after_fluctuation(fz):
    """§11 P5: with gauge fields and a J-symmetric Higgs fluctuation, D_A still has JD = DJ and is odd, and
    ⟨Jξ, D_A η⟩ is antisymmetric and nonzero on H⁺ (KO 2: the chiral Pfaffian action exists)."""
    fuzzy, P, gen, theta, Ls = fz
    nab = [P.covariant(Ls[mu], P.random_gauge_field(gen)) for mu in range(4)]
    Phi0 = torch.kron(P.IM, P.D_F(theta))
    x, y = P.random_algebra(gen), P.random_algebra(gen)
    h = x @ (Phi0 @ y - y @ Phi0)
    h = 0.5 * (h + h.conj().T)
    D = P.dirac_fluct(nab, Phi0 + 0.1 * (h + P.J_conj(h, P.U_MF)))
    assert torch.allclose(P.U @ D.conj(), D @ P.U) and torch.allclose(P.G @ D, -D @ P.G)
    M = P.U.conj().T @ D
    Pp = torch.diag((torch.diagonal(P.G).real > 0).to(fuzzy.CT))
    assert torch.allclose(M, -M.T) and float((Pp @ M @ Pp).norm()) > 1.0



def test_product_record_defines_D_A(fz):
    """Record format 2 (harness/README.md, link 2). A ProductConfig point is rewritten as exact ℚ(i) coordinates in the
    fixed carrier_basis() basis (record.py), with L_μ separate (anti-Hermitian, traceless) and Tr_{H_F} A_μ = 0. The
    tuple defines D_A and reproduces the training D_A to rounding. The stored operator is the one of
    vac_DA_gauge_covariance. Uses its own generator, so the shared one is not advanced."""
    from spectral import dynamics, record
    fuzzy, P, _, theta, _ = fz
    g = torch.Generator().manual_seed(7)
    C = dynamics.ProductConfig(P, theta)
    nX, nH = C.dims
    x = 0.3 * torch.randn(4, nX // 4, generator=g, dtype=DTYPE)
    y = 0.3 * torch.randn(nH, generator=g, dtype=DTYPE)
    rec = record.record_config(C, x, y)
    assert rec["format"] == "ccm-fuzzy-record/2"
    assert len(rec["K"]) == 15 and rec["meta"]["preimage_residual"] < 1e-12
    nab, _ = record.fields_from_record(P, rec)
    for mu in range(4):                       # L is the Barrett–Glaser variable (traceless, nonzero); A is unimodular
        Lt = torch.tensor([[complex(float(record.unq(z[0])), float(record.unq(z[1]))) for z in row]
                           for row in rec["L"][mu]], dtype=torch.complex128)
        Lm = 0.5 * (Lt - Lt.conj().T)
        assert abs(complex(torch.trace(Lm))) < 1e-12 and float(Lm.norm()) > 1e-3
        AJ = nab[mu] - torch.kron(P.ad(Lm), P.IF)              # = A_μ + J A_μ J⁻¹
        A, _ = record.gauge_preimage(P, AJ, tuple(rec["K"]))
        X, _ = record.split_trace(P.N, record.assemble(P.N, A))
        assert float(X.norm()) < 1e-10 * float(AJ.norm())
    assert all(isinstance(t, str) and "/" in t for t in rec["theta"])
    D0 = P.dirac_fluct(*C.fields(x, y))
    D1 = P.dirac_fluct(*record.fields_from_record(P, rec))
    assert float((D1 - D0).norm() / D0.norm()) < 1e-12



def _carrier_counts(P):
    """(anti-Hermitian carrier, physical A + JAJ⁻¹, physical with Tr_{H_F} A = 0) real dimensions."""
    from spectral import fuzzy
    N = P.N
    anti = torch.stack([0.5 * (x - x.conj().T) for x in P.carrier_basis()])
    X = anti.reshape(len(anti), -1)
    _, s, Vh = torch.linalg.svd(torch.cat([X.real, X.imag], 1), full_matrices=False)
    r = int((s > 1e-9 * s[0]).sum())
    n = X.shape[1]
    E = torch.complex(Vh[:r, :n], Vh[:r, n:]).reshape(r, *anti.shape[1:])
    phys = torch.stack([e + P.J_conj(e, P.U_MF) for e in E])
    T = torch.stack([e.reshape(N * N, 32, N * N, 32).diagonal(dim1=1, dim2=3).sum(-1).reshape(-1) for e in E])
    _, s2, Vh2 = torch.linalg.svd(torch.cat([T.real, T.imag], 1).T, full_matrices=True)
    null = Vh2[int((s2 > 1e-9 * s2[0]).sum()):]
    return r, fuzzy.real_dim(phys), fuzzy.real_dim(torch.einsum("jk,kab->jab", null.to(phys.dtype), phys))


def test_real_form_carrier_and_unimodular_cut(ccm):
    """Real form M_N(ℝ) ⊗ A_F (RealForm.lean): the anti-Hermitian carrier is u(N) ⊕ sp(N) ⊕ u(3N), of dimension 12N² + N
    (13 at N = 1, as Chamseddine–Connes). A + JAJ⁻¹ is injective on it, and Tr_{H_F} A = 0 is a genuine cut of N²
    (13 → 12 at N = 1). Contrast with the complex model: 15/14/14 at N = 1, 60/59/56 at N = 2. Order one and KO 2 hold
    with real data."""
    from spectral import fuzzy
    for N, want in ((1, (13, 13, 12)), (2, (50, 50, 46))):
        assert _carrier_counts(fuzzy.FuzzyProduct(N=N, data=ccm, real=True)) == want
    assert _carrier_counts(fuzzy.FuzzyProduct(N=1, data=ccm)) == (15, 14, 14)
    P = fuzzy.FuzzyProduct(N=2, data=ccm, real=True)
    g = torch.Generator().manual_seed(11)
    Ls = [P.random_L(g) for _ in range(4)]
    assert all(float(L.imag.abs().max()) == 0 and torch.allclose(L, -L.T) for L in Ls)
    D = P.dirac(Ls, torch.randn(10, generator=g, dtype=DTYPE))
    assert torch.allclose(P.U @ D.conj(), D @ P.U) and torch.allclose(P.G @ D, -D @ P.G)
    a, b = P.full(P.random_algebra(g)), P.full(P.random_algebra(g))
    bo, c = P.J_conj(b), D @ a - a @ D
    assert float((c @ bo - bo @ c).abs().max()) < 1e-10


def _qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return [a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0]


def test_real_higgs_doublet_coordinates(ccm):
    """RealHiggs.lean in the frozen π_F basis. The finite one-form π_F(a)[D_F, π_F(b)] = Ω(P₁, P₂) with
    P₁ = λ_a(q_b − λ_b), P₂ = −q_a(q_b − λ_b) (`oneForm_F`), and Ω(q₁, q₂)* = Ω(q₂*, q₁*) (`fmat_omegaF_conjTranspose`).
    H(φ) = Ψ(φ^†, φ) is Hermitian (`higgsPhi_conjTranspose`). Its span is the real Higgs carrier the real ProductConfig
    samples (lands in: `higgsPhi_mem`; fills: `exists_higgsPhi`), of rank 4N², so φ is faithful (`higgsPhi_injective`)."""
    from spectral import dynamics, fuzzy, record_real as RR
    g = torch.Generator().manual_seed(13)
    theta = _theta(triple.AdmissibleDirac(ccm), 3)
    for N in (1, 2):
        P = fuzzy.FuzzyProduct(N=N, data=ccm, real=True)
        Om, DF = RR.omega_basis(P, theta), P.D_F(theta)
        for _ in range(4):
            va, vb = (torch.randn(24, generator=g, dtype=DTYPE).tolist() for _ in range(2))
            pa, pb = RR.piF_of(P, va), RR.piF_of(P, vb)
            iq = lambda v: [v[0], v[1], 0.0, 0.0]
            r = [x - y for x, y in zip(vb[2:6], iq(vb))]
            lhs = pa @ (DF @ pb - pb @ DF)
            rhs = RR.omega(Om, _qmul(iq(va), r), [-x for x in _qmul(va[2:6], r)])
            assert float((lhs - rhs).norm() / lhs.norm()) < 1e-13
        q1, q2 = (torch.randn(4, generator=g, dtype=DTYPE).tolist() for _ in range(2))
        assert torch.equal(RR.omega(Om, q1, q2).conj().T, RR.omega(Om, RR.qconj(q2), RR.qconj(q1)))
        Hd = RR.higgs_design(P, Om)
        assert all(torch.equal(h, h.conj().T) for h in Hd) and fuzzy.real_dim(Hd) == 4 * N * N
        C = dynamics.ProductConfig(P, theta)
        assert C.dims[1] == 4 * N * N
        assert max(fuzzy.in_span(h, Hd) for h in C.Hb) < 1e-12 and max(fuzzy.in_span(h, C.Hb) for h in Hd) < 1e-12


def test_real_record_round_trip(ccm, tmp_path):
    """Real-form record "ccm-fuzzy-real-record/1" (record_real.py). The coordinates are L (real antisymmetric), the
    unimodular part of A in exact rational-nullspace bases, τ (Tr_{H_F} A = i·τ, the N(N+1)/2 genuine trace directions)
    and φ ∈ M_N(ℍ). The gauge coordinates are a coordinate system: rank 12N² + N = 50 at N = 2, and 47 with τ = 0. A real
    ProductConfig point round-trips to rounding, through JSON. Unimodular fits: a pure ad(L) point has τ = 0 exactly, with
    L recovered; on a generic point the τ = 0 fit fails (the cut is genuine)."""
    from spectral import dynamics, fuzzy, record_real as RR
    g = torch.Generator().manual_seed(17)
    theta = _theta(triple.AdmissibleDirac(ccm), 4)
    P = fuzzy.FuzzyProduct(N=2, data=ccm, real=True)
    F = RR.RealFrame(P)
    assert fuzzy.real_dim(RR.gauge_design(P, F)) == 50 and fuzzy.real_dim(RR.gauge_design(P, F, True)) == 47
    C = dynamics.ProductConfig(P, theta)
    assert C.dims == (200, 16)
    x = 0.3 * torch.randn(4, 50, generator=g, dtype=DTYPE)
    y = 0.3 * torch.randn(16, generator=g, dtype=DTYPE)
    rec = RR.record_config(C, x, y)
    assert rec["format"] == "ccm-fuzzy-real-record/1" and rec["unimodular"] == [False] * 4
    assert rec["meta"]["fit_residual_gauge"] < 1e-12 and rec["meta"]["fit_residual_higgs"] < 1e-12
    RR.save(tmp_path / "r.json", rec)
    rec = RR.load(tmp_path / "r.json")
    D0 = P.dirac_fluct(*C.fields(x, y))
    D1 = P.dirac_fluct(*RR.fields_from_record(P, rec, F))     # also checks Tr_{H_F} A = i·τ and the flags exactly
    assert float((D1 - D0).norm() / D0.norm()) < 1e-12
    assert RR.record_config(C, x, y, unimodular=True)["meta"]["fit_residual_gauge"] > 0.1
    Ls = [P.random_L(g) for _ in range(4)]
    nab = [torch.kron(P.ad(L), P.IF) for L in Ls]
    r2 = RR.record_fields(P, theta, nab, torch.zeros(128, 128, dtype=torch.complex128), F=F, unimodular=True)
    assert r2["unimodular"] == [True] * 4 and r2["meta"]["fit_residual_gauge"] < 1e-12
    assert all(abs(float(RR.unq(r2["L"][mu][0])) - float(Ls[mu][0, 1].real)) < 1e-12 for mu in range(4))
    D2 = P.dirac_fluct(*RR.fields_from_record(P, r2, F))
    assert float((D2 - P.dirac(Ls, theta)).norm() / D2.norm()) < 1e-12


def test_action_o4_symmetry_and_vacuum_factorisation(ccm):
    """Amendment 2026-10-30, on the real form. (1) O(4): rotating the gauge multiplet x_μ ↦ Σ R_μν x_ν leaves
    S = Tr D⁴ + g Tr D² unchanged for orthogonal R (det ±1, including ∇ ↦ −∇), and T_μν ↦ R T Rᵀ
    (`action_rot`, `action_neg`). Vacuity witness: R = 2·1 changes S (`rot_scale_witness`). (2) At A = H = 0,
    S = 32[Tr D_B⁴ + (g + 2 Tr D_F²/32) Tr D_B²] + 4N²(g Tr D_F² + Tr D_F⁴), D_B = Σ γ^μ ⊗ ad(L_μ) (`vac_action_factor`).
    (3) hmc(observables=True) records T, the gauge-only spectrum and the configurations."""
    from spectral import dynamics, fuzzy
    g = torch.Generator().manual_seed(29)
    theta = _theta(triple.AdmissibleDirac(ccm), 5)
    P = fuzzy.FuzzyProduct(N=2, data=ccm, real=True)
    C = dynamics.ProductConfig(P, theta)
    x = 0.3 * torch.randn(4, C.dims[0] // 4, generator=g, dtype=DTYPE)
    y = 0.3 * torch.randn(C.dims[1], generator=g, dtype=DTYPE)
    S = lambda xx: float(P.spectral_action(P.dirac_fluct(*C.fields(xx, y)), -2.5))
    T = lambda xx: dynamics.inertia(C.fields(xx, y)[0], 512)
    s0, T0 = S(x), T(x)
    for det in (1, -1):
        Q, _ = torch.linalg.qr(torch.randn(4, 4, generator=g, dtype=DTYPE))
        if torch.linalg.det(Q) * det < 0:
            Q[:, 0] = -Q[:, 0]
        assert abs(S(Q @ x) - s0) / abs(s0) < 1e-11
        assert torch.allclose(T(Q @ x), Q @ T0 @ Q.T, atol=1e-12)
    assert abs(S(-x) - s0) / abs(s0) < 1e-12
    assert abs(S(2 * x) - s0) / abs(s0) > 0.1
    assert torch.allclose(T0, T0.T) and float(torch.linalg.eigvalsh(T0).min()) > 0
    Ls = [P.random_L(g) for _ in range(4)]
    for gc in (-2.0, 1.0):
        DB = sum(torch.kron(P.gamma[m], P.ad(Ls[m])) for m in range(4))
        F = P.D_F(theta)
        tr = lambda M: float(torch.trace(M).real)
        DB2, F2 = DB @ DB, F @ F
        want = 32 * (tr(DB2 @ DB2) + (gc + 2 * tr(F2) / 32) * tr(DB2)) + 4 * 4 * (gc * tr(F2) + tr(F2 @ F2))
        got = float(P.spectral_action(P.dirac(Ls, theta), gc))
        assert abs(got - want) / abs(want) < 1e-12
    P1 = fuzzy.FuzzyProduct(N=1, data=ccm, real=True)
    r = dynamics.hmc(dynamics.ProductConfig(P1, theta), -2.0, n_therm=2, n_meas=4, spectrum_every=2, observables=True)
    assert r["T"].shape == (4, 4) and (np.diff(r["T"], axis=1) <= 1e-12).all()
    assert r["gauge_spectra"].shape == (2, 128) and r["configs"].shape == (2, sum(dynamics.ProductConfig(P1, theta).dims))


# ---------------------------------------------------------------- §11 G2a: classical dynamics

def test_yukawa_vacuum_erases_hierarchy_and_switches_off_majorana(fz):
    """§11 G2a(2): S = Tr D_F⁴ + g Tr D_F² over D(Y) attains its bound −(g²/4)·dim at |Y_ν|² = |Y_u|² = |Y_e|² =
    |Y_d|² = −g/2 with Y_R = 0 (Y_R ≠ 0 splits the seesaw pair). Two random starts."""
    from spectral import dynamics
    _, P, _, _, _ = fz
    g = -2.0
    for seed in (0, 5):
        th = torch.randn(10, generator=torch.Generator().manual_seed(seed), dtype=DTYPE).requires_grad_(True)
        def S():
            DF = P.D_F(th)
            D2 = DF @ DF
            return torch.trace(D2 @ D2).real + g * torch.trace(D2).real
        s = dynamics.minimise([th], S, steps=3000)
        assert abs(s - (-(g * g / 4) * 32)) < 1e-6
        mod = dynamics.yukawa_moduli(th.detach())
        assert torch.allclose(mod[:4], torch.full((4,), -g / 2, dtype=DTYPE), atol=1e-5) and float(mod[4]) < 1e-5


def test_product_action_gauge_invariant_order_one_and_witness(fz):
    """§11 G2a(1,3,4): the sector formula equals the full trace; S is gauge invariant; configuration-space D_A
    (∇ = X + JXJ⁻¹, Φ = D_F + h + JhJ⁻¹ with h a one-form) satisfy order-one. Vacuity witness: a matrix-valued
    Yukawa Σ L(φᵢ)⊗Eᵢ with non-central φᵢ breaks order-one."""
    from spectral import dynamics, fuzzy
    _, P, gen, theta, _ = fz
    C = dynamics.ProductConfig(P, theta)
    nX, nH = C.dims
    assert (nX, nH) == (236, 32)                     # 4 × 59 physical ∇ directions (G2c), Higgs 32
    x = 0.3 * torch.randn(4, nX // 4, generator=gen, dtype=DTYPE)
    y = 0.3 * torch.randn(nH, generator=gen, dtype=DTYPE)
    nab, Phi = C.fields(x, y)
    D = P.dirac_fluct(nab, Phi)
    S, _ = C.action(nab, Phi, -2.0)
    assert abs(float(S - P.spectral_action(D, -2.0))) / abs(float(S)) < 1e-11
    u = torch.linalg.matrix_exp(P.random_gauge_field(gen))
    Um = u @ P.J_conj(u, P.U_MF)
    Su, _ = C.action([Um @ n @ Um.conj().T for n in nab], Um @ Phi @ Um.conj().T, -2.0)
    assert abs(float(Su - S)) / abs(float(S)) < 1e-11
    def order_one(Dop):
        a, b = P.full(P.random_algebra(gen)), P.full(P.random_algebra(gen))
        bo, c = P.J_conj(b), Dop @ a - a @ Dop
        return float((c @ bo - bo @ c).abs().max())
    assert order_one(D) < 1e-10
    herm = lambda A: ((A + A.conj().T) / 2).to(fuzzy.CT)
    phis = [herm(torch.randn(2, 2, generator=gen, dtype=DTYPE) + 1j * torch.randn(2, 2, generator=gen, dtype=DTYPE)) for _ in range(10)]
    Yw = sum(torch.kron(P.L(f), P.DF_basis[i]) for i, f in enumerate(phis))
    Yw = (Yw + Yw.conj().T) / 2
    assert order_one(P.dirac_fluct(nab, Yw + P.J_conj(Yw, P.U_MF))) > 1.0


def test_majorana_states_pin_the_product_vacuum(fz):
    """§11 G2a(5), post-hoc formula: with θ fixed, the flow on (X, h) equalises every D_A² eigenvalue at −g/2 except
    the Majorana states (the Majorana block does not fluctuate, §10d), so S_min = −(g²/4)·dim H + n_M (|Y_R|² + g/2)²
    with n_M = 4·N²·2 = 32 at N = 2; Yang–Mills and Higgs-kinetic terms vanish at the vacuum (teacher 101's θ)."""
    from spectral import dynamics, identify
    _, P, _, _, _ = fz
    th = identify.teacher(triple.AdmissibleDirac(), 101, BETA)[0].detach()
    C = dynamics.ProductConfig(P, th)
    nX, nH = C.dims
    gg = torch.Generator().manual_seed(100)
    x = (0.3 * torch.randn(4, nX // 4, generator=gg, dtype=DTYPE)).requires_grad_(True)
    y = (0.3 * torch.randn(nH, generator=gg, dtype=DTYPE)).requires_grad_(True)
    g = -2.0
    s = dynamics.minimise([x, y], lambda: C.action(*C.fields(x, y), g)[0], steps=3000, lr=0.01)
    YR2 = float(dynamics.yukawa_moduli(th)[4])
    assert abs(s - (-(g * g / 4) * 512 + 32 * (YR2 + g / 2) ** 2)) < 1e-3
    with torch.no_grad():
        _, parts = C.action(*C.fields(x, y), g)
    assert float(parts["YM"]) < 1e-6 and float(parts["HK"]) < 1e-6


# ---------------------------------------------------------------- the grading (DoubledKO §5–§6)

def test_gammaMix_even_gammaGen_not(data, shipped):
    """gammaMix_even_gammaGen_not: Γm commutes with the whole CC-doubled algebra; gammaGen does not."""
    W = admissible.window_operators(data).astype(float)
    Gm, Gs = admissible.grading_matrix(data), admissible.grading_matrix(shipped)
    assert all(np.allclose(Gm @ a, a @ Gm) for a in W)
    assert sum(not np.allclose(Gs @ a, a @ Gs) for a in W) == 8          # the 8 mixing colour gens


def test_gammaMixGen_mul_self_and_swapJ_gammaMixGen(data, shipped):
    """gammaMixGen_mul_self, swapJ_gammaMixGen: Γm² = 1 and JΓmJ = −Γm (ε″ = −1, same grading).
    Vacuity witness: the shipped grading is mapped to neither +itself nor −itself."""
    G, J = admissible.grading_matrix(data), admissible.swapJ_matrix(data)
    assert np.array_equal(G @ G, np.eye(64)) and np.array_equal(J @ J, np.eye(64))
    assert np.array_equal(J @ G @ J, -G)
    Gs = admissible.grading_matrix(shipped)
    assert not np.array_equal(J @ Gs @ J, Gs) and not np.array_equal(J @ Gs @ J, -Gs)


def test_isOddFor_gammaMixGen_majoranaLH(data):
    """isOddFor_gammaMixGen_majoranaLH: the (non-SM) Lean witness D = mk4 0 Y Y 0 is odd for Γm."""
    sys.path.insert(0, str(admissible.COMPUTATIONS))
    from ncg_twist_codimension import Lam, Rho, cz
    e00 = cz(4)
    e00[0, 0, 0] = 1
    Y = (Lam(e00) @ Rho(e00)).astype(float)
    z = np.zeros_like(Y)
    D, G = np.block([[z, Y], [Y.T, z]]), admissible.grading_matrix(data)
    assert np.allclose(G @ D + D @ G, 0)


def test_admissible_span_J_invariant(data, shipped):
    """Under Γm the admissible span splits exactly into J-even + J-odd (48 + 28 = 76); under the
    shipped grading it does not (18 + 6 < 48), because J does not preserve gammaGen-oddness."""
    def split(d):
        E, C = d["blocks"].astype(float), d["conj"].astype(float)
        dims = []
        for eps in (+1, -1):
            s = np.linalg.svd(np.stack([(e - eps * C @ e.T @ C).ravel() for e in E], 1), compute_uv=False)
            dims.append(int((s < 1e-9 * s[0]).sum()))
        return dims, len(E)
    (jp, jm), n = split(data)
    assert (jp, jm, n) == (48, 28, 76)
    (jp, jm), n = split(shipped)
    assert (jp, jm, n) == (18, 6, 48) and jp + jm < n


# ---------------------------------------------------------------- the operator

@pytest.mark.parametrize("seed", range(5))
def test_dirac_self_adjoint_and_odd_for_grading(model, seed):
    rep = triple.exactness_report(model(_theta(model, seed)), model.Gamma)
    assert rep["self_adjoint"] == 0.0 and rep["odd"] < 1e-12
    assert rep["H_symmetric"] < 1e-12 and rep["H_min_eig"] > -1e-12


def test_H_spectrum_paired(model):
    """Every nonzero level of H = D² is at least 2-fold degenerate (why eigh backward is avoided)."""
    w = torch.linalg.eigvalsh(_H(model, 1)).numpy()
    nz = np.round(w[w > 1e-9], 8)
    _, counts = np.unique(nz, return_counts=True)
    assert counts.min() >= 2


# ---------------------------------------------------------------- Gibbs / Umegaki / KMS

def test_gibbs_trace_one(model):
    sigma, _ = triple.gibbs(_H(model, 2), BETA)
    assert abs(float(triple._tr(sigma)) - 1) < 1e-12


def test_gibbs_isEpsKMSOn_zero(model):
    """KMSDock: the Gibbs state meets the window certificate with ε = 0."""
    H = _H(model, 3)
    sigma, _ = triple.gibbs(H, BETA)
    assert float(triple.kms_defect(sigma, H, BETA, model.W)) < 1e-10
    # Vacuity witness: the reversed twist (hamFlow at +iβ, not −iβ) is NOT met by the same state,
    # so the zero above certifies modularFlow_gibbs_eq_hamFlow's sign, not just any conjugation.
    assert float(triple.kms_defect(sigma, H, -BETA, model.W)) > 1e-3


def test_umegaki_gibbs_eq_free_energy(model):
    """S(ρ‖σ_β) = β(E(ρ) − F_β) − S(ρ), for ρ the Gibbs state of a different admissible H."""
    H, H0 = _H(model, 4), _H(model, 5)
    rho, log_rho = triple.gibbs(H0, 0.7)
    _, log_sigma = triple.gibbs(H, BETA)
    lhs = triple.umegaki(rho, log_rho, log_sigma)
    rhs = BETA * (triple.energy(rho, H) - triple.free_energy(H, BETA)) - triple.vn_entropy(rho, log_rho)
    assert abs(float(lhs - rhs)) < 1e-12


def test_freeEnergy_le_of_state_and_eq_iff_gibbs(model):
    """Gap ≥ 0 on other states (freeEnergy_le_of_state); = 0 at the Gibbs state (… _eq_iff_gibbs)."""
    H = _H(model, 6)
    sigma, log_sigma = triple.gibbs(H, BETA)
    assert abs(float(triple.free_energy_gap(sigma, log_sigma, H, BETA))) < 1e-12
    for s in range(7, 12):
        rho, log_rho = triple.gibbs(_H(model, s), BETA)
        assert float(triple.free_energy_gap(rho, log_rho, H, BETA)) > 0


# ---------------------------------------------------------------- the recurrence

@pytest.fixture(scope="module")
def trajectory(model):
    H, H0 = _H(model, 13), _H(model, 14)
    _, L0 = triple.gibbs(H0, BETA)
    return H, L0, recurrence.run(H, BETA, ETA, L0, steps=40, W=model.W)   # raises on any violation


def test_recurrence_certificates_hold(trajectory):
    _, _, traj = trajectory
    assert max(traj.identity_residual) < 1e-12
    assert all(b <= a + 1e-12 for a, b in zip(traj.gap, traj.gap[1:]))
    assert traj.kms[0] > 1e-2 and traj.kms[-1] < 1e-4          # a real defect, driven to ~0


def test_recurrence_explicit_modulus(model, trajectory):
    """L_t + βH = (1−η)^t (L_0 + βH): an affine contraction with K = 1 − η."""
    H, L0, _ = trajectory
    L = L0
    for t in range(1, 11):
        L = recurrence.step(L, H, BETA, ETA)
        assert torch.allclose(L + BETA * H, (1 - ETA) ** t * (L0 + BETA * H), atol=1e-12)


def test_recurrence_rates_exact_vs_asymptotic(trajectory):
    """Only the log-space contraction is exact. The gap (relative entropy, second order in
    L − L*) reaches (1−η)² only asymptotically, and the KMS defect (first order) reaches (1−η).
    Guards the claim that goes into any Lean statement: the modulus lives in log space."""
    H, L0, traj = trajectory
    eye = torch.eye(H.shape[-1], dtype=DTYPE)
    dev, L = [], L0
    for _ in range(len(traj.gap)):                                    # ‖L − L*‖ modulo multiples of I
        X = L + BETA * H
        dev.append(float((X - X.diagonal().mean() * eye).norm()))
        L = recurrence.step(L, H, BETA, ETA)
    log_r = [b / a for a, b in zip(dev, dev[1:])]
    gap_r = [b / a for a, b in zip(traj.gap, traj.gap[1:])]
    kms_r = [b / a for a, b in zip(traj.kms, traj.kms[1:])]
    # exact at every step (1e-9: float64 cancellation once ‖L − L*‖ has shrunk by (1−η)^40)
    assert max(log_r) - min(log_r) < 1e-9 and abs(log_r[0] - (1 - ETA)) < 1e-12
    assert max(gap_r) - min(gap_r) > 1e-2                            # the gap ratio is NOT constant
    assert abs(gap_r[-1] - (1 - ETA) ** 2) < 1e-3                    # … it is (1−η)² only asymptotically
    assert abs(kms_r[-1] - (1 - ETA)) < 1e-3


def test_recurrence_fixed_point_is_gibbs(model):
    H = _H(model, 15)
    sigma, log_sigma = triple.gibbs(H, BETA)
    # L is unnormalised, so the step moves log σ by a multiple of I; the STATE is fixed.
    rho, _ = recurrence.normalized_state(recurrence.step(log_sigma, H, BETA, ETA))
    assert torch.allclose(rho, sigma, atol=1e-12)


def test_gradients_finite_through_degenerate_spectrum(model):
    """Backprop from the final KMS defect and gap to θ is finite despite H's paired spectrum."""
    theta = _theta(model, 16).clone().requires_grad_(True)
    H = triple.hamiltonian(model(theta))
    _, L0 = triple.gibbs(_H(model, 17), BETA)
    traj = recurrence.run(H, BETA, ETA, L0.detach(), steps=5, W=model.W)
    loss = triple.kms_defect(traj.rho, H, BETA, model.W) + triple.free_energy_gap(traj.rho, traj.log_rho, H, BETA)
    loss.backward()
    assert torch.isfinite(theta.grad).all() and theta.grad.abs().max() > 0


# ---------------------------------------------------------------- §11 G3: identification on the product
@pytest.fixture(scope="module")
def g3():
    from spectral import product_identify as pid
    prod = pid.Product()
    gen = torch.Generator().manual_seed(5)
    q_t, q_s, q_0 = (0.3 * torch.randn(prod.dim, generator=gen, dtype=torch.float64) for _ in range(3))
    T = pid.teacher_data(prod, q_t)
    A = pid.algebra_ops(prod, "PS")
    nab, Phi = prod.C.fields(*prod.split(q_0))
    W = pid.window_blocks(prod, A[:4], pid.oneform_basis(A[:3], list(nab) + [Phi])[:5])
    Wd = pid.on_device(W, "cpu", torch.complex128)
    return pid, prod, T, W, Wd, q_s


def _full(prod, blocks_pp_mm=None, blocks_pm_mp=None):
    """Assemble a full operator in the γ-ordered basis from its blocks."""
    h = prod.half
    Z = torch.zeros(h, h, dtype=torch.complex128)
    pp, mm = blocks_pp_mm if blocks_pp_mm is not None else (Z, Z)
    pm, mp = blocks_pm_mp if blocks_pm_mp is not None else (Z, Z)
    return torch.cat([torch.cat([pp, pm], 1), torch.cat([mp, mm], 1)], 0)


def test_product_window_is_orthonormal_and_graded(g3):
    """The window is Frobenius-orthonormal over ℝ on the full space (blocks carry the whole norm) and graded."""
    pid, prod, T, W, Wd, q_s = g3
    full = [_full(prod, blocks_pp_mm=(w[0], w[1])) for w in W["WE"]] + [_full(prod, blocks_pm_mp=(w[0], w[1])) for w in W["WO"]]
    V = torch.stack([torch.cat([f.real.reshape(-1), f.imag.reshape(-1)]) for f in full])
    assert torch.allclose(V @ V.T, torch.eye(len(V), dtype=torch.float64), atol=1e-12)


def test_product_blocked_kms_defect_matches_full(g3):
    """The grading-blocked defect equals triple.kms_defect_matrix on the assembled full operators
    (KMSDock: the quantity IsEpsKMSOn bounds), loss and ε, at a student H ≠ teacher H."""
    pid, prod, T, W, Wd, q_s = g3
    Hb = pid.H_blocks(prod.X(q_s))
    loss, eps = pid.kms_eval(Hb, T["tau"], T["beta"], Wd)
    full = [_full(prod, blocks_pp_mm=(w[0], w[1])) for w in W["WE"]] + [_full(prod, blocks_pm_mp=(w[0], w[1])) for w in W["WO"]]
    M = triple.kms_defect_matrix(_full(prod, T["tau"]), _full(prod, Hb), T["beta"], torch.stack(full))
    assert abs(loss - float((M.abs() ** 2).mean())) <= 1e-10 * loss
    assert abs(eps - float(M.abs().max())) <= 1e-10 * eps
    assert eps > 1e-6                                              # a real signal, not zero by construction


def test_product_defect_zero_at_gibbs_and_data_path_is_gibbs_path(g3):
    """gibbs_isEpsKMSOn_zero on the product window; the data's β-path equals gibbs(H*, sβ) (§10h on the product)."""
    pid, prod, T, W, Wd, q_s = g3
    assert pid.kms_eval(T["H"], T["tau"], T["beta"], Wd)[1] <= 1e-13
    s, tau_s = pid.data_path(T["tau"])[4]
    g_s, _ = pid.gibbs_blocks(T["H"], s * T["beta"])
    assert max(float((a - b).norm()) for a, b in zip(tau_s, g_s)) <= 1e-12


def test_product_kms_linearisation_matches_finite_differences(g3):
    """δM_ab = −Tr(τ b δσ(a)) with the Fréchet derivative of e^{−βH}, against central differences of the forward defect."""
    pid, prod, T, W, Wd, q_s = g3
    S = pid.sketch_elements(W, 2, 3, "cpu", torch.complex128)
    dirs = [0, 100, prod.dim - 1]                                   # a gauge, a base and a Higgs coordinate
    J = pid.sketch_jacobian(prod, T, S, device="cpu", dirs=dirs)
    for col, k in enumerate(dirs):
        e = torch.zeros(prod.dim, dtype=torch.float64)
        e[k] = 1.0
        h = 1e-5
        Mp = pid.sketch_defect(pid.H_blocks(prod.X(T["q"] + h * e)), T["tau"], T["beta"], S)
        Mm = pid.sketch_defect(pid.H_blocks(prod.X(T["q"] - h * e)), T["tau"], T["beta"], S)
        fd = (Mp - Mm) / (2 * h)
        assert float((fd - J[:, col]).norm() / J[:, col].norm()) < 1e-6


def test_product_gauge_tangent_in_configuration_space(g3):
    """[ξ, D_A] for ξ = X + JXJ⁻¹ (X anti-Hermitian in L(M_N) ⊗ π_F(A_F)) lies in the configuration tangent
    (G1 #4 / G2a #3 at the level of the coordinates G3's P2 uses)."""
    pid, prod, T, W, Wd, q_s = g3
    Tg, res = pid.gauge_tangent(prod, T["q"])
    assert res < 1e-10
    D = prod.dirac(T["q"])
    v = Tg[0]
    lhs = (prod.dirac(T["q"] + 1e-3 * v) - D) / 1e-3                # D is affine in q
    assert float(lhs.norm()) > 1e-6


def test_product_complex_matrix_eeb_holds_at_gibbs(g3):
    """The matrix EEB βC(H) ⪰ D_op(A‖B), ported to complex (ᵀ → *), holds at the Gibbs state and stationarity is exact."""
    pid, prod, T, W, Wd, q_s = g3
    me, stat, _ = pid.eeb_check(T["tau"], Wd, T["H"], T["beta"])
    assert me >= -1e-9 and stat <= 1e-12


def test_product_complex_eeb_survives_a_window_closed_under_i(g3):
    """A real-orthonormal window whose span is closed under i (w and i·w both present, as for M_N(ℂ) ⊗ A_PS) has a
    singular complex Gram matrix. The EEB is built on a complex ONB of the span, so it stays finite and holds at Gibbs."""
    pid, prod, T, W, Wd, q_s = g3
    WE = W["WE"]
    v = torch.cat([WE[:2], 1j * WE[:2]]).reshape(4, -1)
    R = torch.cat([v.real, v.imag], 1)
    _, s, Vh = torch.linalg.svd(R, full_matrices=False)
    n = Vh.shape[1] // 2
    W2 = {"WE": (Vh[:, :n] + 1j * Vh[:, n:]).reshape(4, *WE.shape[1:]), "WO": W["WO"]}
    Wd2 = pid.on_device(W2, "cpu", torch.complex128)
    assert len(pid.complex_onb(Wd2["WE"])) == 2                       # complex dimension 2, real dimension 4
    me, stat, _ = pid.eeb_check(T["tau"], Wd2, T["H"], T["beta"])
    assert np.isfinite(me) and me >= -1e-9 and stat <= 1e-12


def test_product_g3b_start_is_g3_draw_on_the_parity_plane(g3):
    """G3b's start: the same draw as G3 with the gauge+base block exactly 0 (the fixed point of x ↦ −x), y₀ unchanged;
    and the parity is a unitary symmetry of D: D(−x, y) = (γ_B⊗1) D(x, y) (γ_B⊗1)⁻¹."""
    pid, prod, T, W, Wd, q_s = g3
    a, b = pid.init_q(prod, 1, x0_zero=False), pid.init_q(prod, 1, x0_zero=True)
    assert torch.equal(a[prod.nX:], b[prod.nX:]) and float(b[:prod.nX].abs().max()) == 0.0
    G = torch.kron(prod.P.gamma_B, torch.eye(128, dtype=torch.complex128))
    q = T["q"]
    Dr = prod.dirac(torch.cat([-q[:prod.nX], q[prod.nX:]]))
    assert float((Dr - G @ prod.dirac(q) @ torch.linalg.inv(G)).norm()) < 1e-12


# ---------------------------------------------------------------- §11 G3-S run: pipeline pieces on small synthetic blocks
class _MiniProd:
    """Stand-in for Product (h = 6, K = 3): the G3-S functions read only X0, B, dim, half and X(q)."""

    def __init__(self, seed=0, h=6, K=3):
        g = torch.Generator().manual_seed(seed)
        c = lambda *s: torch.complex(torch.randn(*s, generator=g, dtype=torch.float64), torch.randn(*s, generator=g, dtype=torch.float64))
        self.half, self.dim = h, K
        self.X0, self.B = c(h, h) / h, c(K, h, h) / h

    def X(self, q, B=None, X0=None):
        B = self.B if B is None else B
        X0 = self.X0 if X0 is None else X0
        return X0 + torch.einsum("k,kij->ij", q.to(B.dtype), B)


def _odd_full(bl):
    h = bl.shape[-1]
    Z = torch.zeros(2 * h, 2 * h, dtype=bl.dtype)
    Z[:h, h:], Z[h:, :h] = bl[0], bl[1]
    return Z


def _mini_teacher(pid, mp, seed=1):
    q = 0.7 * torch.randn(mp.dim, generator=torch.Generator().manual_seed(seed), dtype=torch.float64)
    Hs = pid.H_blocks(mp.X(q))
    beta = 4.0 / float(max(torch.linalg.eigvalsh(H)[-1] for H in Hs))
    tau, _ = pid.gibbs_blocks(Hs, beta)
    return q, Hs, beta, tau


def test_g3s_two_point_and_moments_match_full_traces():
    """Ω_ij = Tr(τ o_i o_j) from blocks equals the full-matrix trace; direct moments equal Tr(τ B̃_k B̃_l); and the
    window route m = C Ω Cᵀ reproduces them when the model directions lie in the span of the ONB."""
    from spectral import product_identify as pid
    mp = _MiniProd()
    q, Hs, beta, tau = _mini_teacher(pid, mp)
    tf = torch.block_diag(*tau)
    targets = torch.cat([torch.stack([mp.X0, mp.X0.mH])[None], torch.stack([mp.B, mp.B.mH], 1)])     # (K+1, 2, h, h)
    extra = torch.randn(2, 2, mp.half, mp.half, dtype=torch.complex128, generator=torch.Generator().manual_seed(3))
    Qf, _ = torch.linalg.qr(torch.cat([targets, extra]).reshape(len(targets) + 2, -1).T)
    Ob = Qf.T.reshape(-1, 2, mp.half, mp.half)                                                       # complex ONB
    ObT = tuple(Ob[:, k].transpose(-1, -2).reshape(len(Ob), -1).contiguous() for k in (0, 1))
    Om = pid.window_two_point(Ob, ObT, tau, chunk=2)
    full = torch.stack([_odd_full(o) for o in Ob])
    Om_ref = torch.einsum("xy,iyz,jzx->ij", tf, full, full)
    assert float((Om - Om_ref).abs().max()) < 1e-12
    md = pid.direct_moments(mp, tau, "cpu")
    Bt = torch.stack([_odd_full(t) for t in targets])
    md_ref = torch.einsum("xy,iyz,jzx->ij", tf, Bt, Bt)
    assert float((md - md_ref).abs().max()) < 1e-12
    C, res = pid.config_coeffs(mp, Ob)
    assert res < 1e-12
    assert float((C @ Om @ C.T - md).abs().max()) < 1e-12


def test_g3s_lift_is_exact_and_truth_is_stationary():
    """H(θ, Θ) at (q, qqᵀ) is H(q); the free energy's gradient (the moment mismatch) vanishes at the truth."""
    from spectral import product_identify as pid
    mp = _MiniProd()
    q, Hs, beta, tau = _mini_teacher(pid, mp)
    Hl = pid.lifted_H(mp.X0, mp.B, q, torch.outer(q, q))
    assert max(float((a - b).norm()) for a, b in zip(Hl, Hs)) < 1e-12
    mom, imag = pid.moment_data(pid.direct_moments(mp, tau, "cpu"))
    assert imag < 1e-12
    th, S = q.clone().requires_grad_(True), torch.outer(q, q).requires_grad_(True)
    pid.free_energy(mp.X0, mp.B, th, S, beta, mom).backward()
    assert float(th.grad.abs().max()) < 1e-10 and float(S.grad.abs().max()) < 1e-10


def test_g3s_convex_step_recovers_H_mod_constant():
    """From θ = 0, Θ = 0, the convex step finds Ĥ = H* + c·1 (Gibbs variational principle), on the mini model."""
    from spectral import product_identify as pid
    mp = _MiniProd()
    q, Hs, beta, tau = _mini_teacher(pid, mp)
    mom, _ = pid.moment_data(pid.direct_moments(mp, tau, "cpu"))
    _, _, Hhat, trace = pid.convex_step(mp, mom, beta, "cpu", (100, 200), lambda _: None, Hs=Hs)
    assert pid.h_err(mp, Hhat, Hs) < 1e-6 and trace[-1]["mismatch"] < 1e-8


def test_g3s_refinement_removes_the_constant():
    """The factorisation refinement against Ĥ = H* + c·1 returns to q* (the constant is removed in closed form)."""
    from spectral import product_identify as pid
    mp = _MiniProd()
    q, Hs, beta, tau = _mini_teacher(pid, mp)
    Hhat = tuple(H + 0.3 * torch.eye(mp.half, dtype=H.dtype) for H in Hs)
    q0 = q + 1e-3 * torch.randn(mp.dim, generator=torch.Generator().manual_seed(0), dtype=torch.float64)
    qh, L = pid.refine_mod_const(mp, q0, Hhat, "cpu", schedule=((0.02, 1500), (2e-3, 500), (2e-4, 500)))
    assert L < 1e-8 and float((qh - q).norm() / q.norm()) < 1e-6
