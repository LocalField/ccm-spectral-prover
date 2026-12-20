"""The full model: fuzzy type (0,4) × F. Carrier, real structure, gauge-kinetic fields and the Yang–Mills sector
(build plan §11, G1).

    H = V ⊗ M_N(ℂ) ⊗ H_F          V = ℂ⁴ (the (0,4) Clifford module), H_F our 32-dim F (complex dims)
    A = M_N(ℂ) ⊗ A_F,  π(m ⊗ a) = 1 ⊗ L(m) ⊗ π_F(a)                 (CCM's π on F)
    J = J_B ⊗ J_F,  J_B = (γ¹γ³ ⊗ T)·conj, T: X ↦ X*                 KO 4 × KO 6 = KO 2
    γ = γ_B ⊗ 1 ⊗ Γm,  γ_B = γ¹γ²γ³γ⁴
    D = Σ_μ γ^μ ⊗ ad(L_μ) ⊗ 1 + γ_B ⊗ 1 ⊗ D(θ)          L_μ anti-Hermitian (the base "derivatives"), θ ∈ D(Y)

Fluctuated:  D_A = Σ_μ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ,  ∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹,  A_μ ∈ L(M_N) ⊗ π_F(A_F).

Conventions: everything is complex128. An antilinear map J is stored as a unitary U with J(v) = U·conj(v), so
J X J⁻¹ = U conj(X) U⁻¹ and ⟨Jξ, Dη⟩ = ξᵀ (Uᴴ D) η. M_N(ℂ) is vectorised row-major: L(m) = m ⊗ 1, R(m) = 1 ⊗ mᵀ.
Lean referents: lean/CCM/Fuzzy/ (the product, its KO-2 data, order one, fluctuations, the sector identity,
gauge covariance and the chiral form, uniform in N); the test ↔ theorem table is in harness/README.md, link 5.
"""
import numpy as np
import torch

from . import admissible

CT = torch.complex128


def to_complex_linear(R: np.ndarray) -> np.ndarray:
    """A ℂ-linear real 2n×2n operator (blocks [[a, −b], [b, a]]) as a complex n×n matrix a + ib."""
    return R[..., 0::2, 0::2] + 1j * R[..., 1::2, 0::2]


def to_complex_antilinear(R: np.ndarray) -> np.ndarray:
    """An antilinear real operator (blocks [[c, d], [d, −c]]) as U with J(v) = U·conj(v), U = c + id."""
    return R[..., 0::2, 0::2] + 1j * R[..., 1::2, 0::2]


def clifford_04():
    """γ^μ (anti-Hermitian, (γ^μ)² = −1, anticommuting), γ_B = γ¹γ²γ³γ⁴, and C_B = γ¹γ³ with J_V = C_B·conj
    (C_B conj(γ^μ) C_B⁻¹ = γ^μ, C_B conj(C_B) = −1, γ_B commutes with J_V: KO 4)."""
    I2 = np.eye(2)
    sx = np.array([[0, 1], [1, 0]], complex)
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.array([[1, 0], [0, -1]], complex)
    g = [1j * np.kron(sx, I2), 1j * np.kron(sy, I2), 1j * np.kron(sz, sx), 1j * np.kron(sz, sy)]
    return g, g[0] @ g[1] @ g[2] @ g[3], g[0] @ g[2]


class FuzzyProduct:
    """The (0,4) × F carrier at matrix size N, with D(Y) from the frozen "ccm" basis."""

    def __init__(self, N: int = 2, data: dict | None = None, real: bool = False):
        """real=True: the real form M_N(ℝ) ⊗ A_F with real antisymmetric L_μ (the analogue of Chamseddine–Connes's
        real-valued C^∞(M, A_F)). Its unitary Lie algebra is u(N) ⊕ sp(N) ⊕ u(3N), of dimension 12N² + N, instead of the
        complexified u(N) ⊕ u(N) ⊕ u(2N) ⊕ u(3N), of dimension 15N². Lean: lean/CCM/Fuzzy/RealForm.lean."""
        data = admissible.load("ccm") if data is None else data
        self.N = N
        self.real = real
        g, gB, CB = clifford_04()
        self.gamma = torch.as_tensor(np.stack(g), dtype=CT)               # (4, 4, 4)
        self.gamma_B = torch.as_tensor(gB, dtype=CT)
        # F, in complex form
        self.DF_basis = torch.as_tensor(to_complex_linear(admissible.dirac_basis(data)), dtype=CT)   # (10, 32, 32)
        self.piF = torch.as_tensor(to_complex_linear(data["pi"].astype(float)), dtype=CT)          # (24, 32, 32)
        self.UF = torch.as_tensor(to_complex_antilinear(admissible.swapJ_matrix(data).astype(float)), dtype=CT)
        self.GF = torch.as_tensor(np.diag(np.diag(admissible.grading_matrix(data))[0::2]), dtype=CT)
        # M_N(ℂ)
        T = np.zeros((N * N, N * N))
        for i in range(N):
            for j in range(N):
                T[j * N + i, i * N + j] = 1                                   # vec(X*) = T conj(vec X)
        self.T = torch.as_tensor(T, dtype=CT)
        self.IN, self.IM, self.IF, self.IV = (torch.eye(n, dtype=CT) for n in (N, N * N, 32, 4))
        # the whole space
        self.U = torch.kron(torch.kron(torch.as_tensor(CB, dtype=CT), self.T), self.UF)     # J = U·conj
        self.U_MF = torch.kron(self.T, self.UF)                                             # J on M ⊗ F
        self.G = torch.kron(torch.kron(self.gamma_B, self.IM), self.GF)

    # ---------------------------------------------------------------- building blocks
    def L(self, m):
        return torch.kron(m.contiguous(), self.IN)

    def R(self, m):
        return torch.kron(self.IN, m.T.contiguous())

    def ad(self, Lmu):
        return self.L(Lmu) - self.R(Lmu)

    def D_F(self, theta):
        return torch.einsum("i,iab->ab", theta.to(CT), self.DF_basis)

    def J_conj(self, X, U=None):
        """J X J⁻¹ = U conj(X) U⁻¹ (U unitary)."""
        U = self.U if U is None else U
        return U @ X.conj() @ U.conj().T

    def pi(self, m, a_idx_coeffs):
        """π(Σ m ⊗ a) on M ⊗ F: L(m) ⊗ Σ c_k π_F(a_k)."""
        return torch.kron(self.L(m), torch.einsum("k,kab->ab", a_idx_coeffs.to(CT), self.piF))

    def full(self, op_MF):
        """1_V ⊗ op on the whole space."""
        return torch.kron(self.IV, op_MF)

    # ---------------------------------------------------------------- Dirac operators
    def dirac(self, Ls, theta):
        """Vacuum D = Σ γ^μ ⊗ ad(L_μ) ⊗ 1 + γ_B ⊗ 1 ⊗ D(θ)."""
        nablas = [torch.kron(self.ad(Lm), self.IF) for Lm in Ls]
        Phi = torch.kron(self.IM, self.D_F(theta))
        return self.dirac_fluct(nablas, Phi)

    def dirac_fluct(self, nablas, Phi):
        """D_A = Σ γ^μ ⊗ ∇_μ + γ_B ⊗ Φ (∇_μ, Φ operators on M ⊗ F)."""
        return sum(torch.kron(self.gamma[mu], nablas[mu]) for mu in range(4)) + torch.kron(self.gamma_B, Phi)

    def covariant(self, Lmu, A_mu):
        """∇_μ = ad(L_μ) ⊗ 1 + A_μ + J A_μ J⁻¹ on M ⊗ F (A_μ anti-Hermitian, in L(M_N) ⊗ π_F(A_F))."""
        return torch.kron(self.ad(Lmu), self.IF) + A_mu + self.J_conj(A_mu, self.U_MF)

    # ---------------------------------------------------------------- the Yang–Mills sector
    @staticmethod
    def sector_terms(nablas, Phi):
        """The three sectors of Tr D_A⁴ / 4: (Laplacian+potential)², Yang–Mills Σ‖F_μν‖², Higgs kinetic Σ‖[∇_μ, Φ]‖²."""
        lap = -sum(n @ n for n in nablas) + Phi @ Phi
        ym = sum(torch.linalg.matrix_norm(nablas[m] @ nablas[n] - nablas[n] @ nablas[m]) ** 2
                 for m in range(4) for n in range(m + 1, 4))
        hk = sum(torch.linalg.matrix_norm(n @ Phi - Phi @ n) ** 2 for n in nablas)
        return torch.trace(lap @ lap).real, ym, hk

    def spectral_action(self, D, g=0.0):
        """S = Tr D⁴ + g Tr D² (the polynomial spectral action of Barrett–Glaser / Pérez-Sánchez)."""
        D2 = D @ D
        return torch.trace(D2 @ D2).real + g * torch.trace(D2).real

    # ---------------------------------------------------------------- random elements (tests, demos)
    def random_L(self, gen):
        A = torch.randn(self.N, self.N, generator=gen, dtype=torch.float64)
        if self.real:
            return (A - A.T).to(CT)
        A = A + 1j * torch.randn(self.N, self.N, generator=gen, dtype=torch.float64)
        return (A - A.conj().T).to(CT)

    def random_algebra(self, gen, n_terms=3):
        """A random element of π(M_N(ℂ) ⊗ A_F) on M ⊗ F."""
        out = 0
        for _ in range(n_terms):
            m = torch.randn(self.N, self.N, generator=gen, dtype=torch.float64).to(CT)
            if not self.real:
                m = m + 1j * torch.randn(self.N, self.N, generator=gen, dtype=torch.float64)
            out = out + self.pi(m, torch.randn(len(self.piF), generator=gen, dtype=torch.float64))
        return out

    def random_gauge_field(self, gen):
        """Anti-Hermitian A_μ in the carrier L(M_N) ⊗ π_F(A_F) (π(A) is a *-algebra, so X − X* stays in it)."""
        X = self.random_algebra(gen)
        return 0.5 * (X - X.conj().T)

    def carrier_basis(self):
        """{L(m) ⊗ π_F(a)} over real bases of M_N(ℂ) and A_F: spans the gauge-field carrier."""
        out = []
        for i in range(self.N):
            for j in range(self.N):
                for u in ((1,) if self.real else (1, 1j)):
                    m = torch.zeros(self.N, self.N, dtype=CT)
                    m[i, j] = u
                    out += [torch.kron(self.L(m), p) for p in self.piF]
        return torch.stack(out)


def in_span(x, basis):
    """Relative residual of x against the complex span of basis. Uses the SVD driver: the default 'gelsy'
    returns garbage (residual 1.0 on an in-span vector) on these rank-deficient systems."""
    Bm = basis.reshape(len(basis), -1).T
    c = torch.linalg.lstsq(Bm, x.reshape(-1, 1), driver="gelsd").solution
    return float((Bm @ c - x.reshape(-1, 1)).norm() / x.norm())


def real_dim(ops):
    X = ops.reshape(len(ops), -1)
    return int(torch.linalg.matrix_rank(torch.cat([X.real, X.imag], 1)))


@torch.no_grad()
def main(N=2, seed=0):
    """G1 demo: the product triple, its gauge-kinetic carrier and the Yang–Mills sector of the spectral action."""
    from . import recurrence, triple
    P = FuzzyProduct(N)
    gen = torch.Generator().manual_seed(seed)
    theta = recurrence.scaled_theta(triple.AdmissibleDirac(), torch.randn(10, generator=gen, dtype=torch.float64), 4.0)
    Ls = [P.random_L(gen) for _ in range(4)]
    A = [P.random_gauge_field(gen) for _ in range(4)]
    nab = [P.covariant(Ls[mu], A[mu]) for mu in range(4)]
    Phi = torch.kron(P.IM, P.D_F(theta))
    D = P.dirac_fluct(nab, Phi)
    eps = round(float((P.U @ P.U.conj())[0, 0].real))
    print(f"(0,4) × F at N = {N}: dim H = {D.shape[0]} (complex);  KO signs ε = {eps}, ε′ = "
          f"{1 if torch.allclose(P.U @ D.conj(), D @ P.U) else '?'}, ε″ = {-1 if torch.allclose(P.U @ P.G.conj(), -P.G @ P.U) else '?'}  ⇒ KO 2")
    carrier = torch.stack([0.5 * (x - x.conj().T) for x in P.carrier_basis()])
    print(f"gauge-kinetic carrier per μ: {real_dim(carrier)} real dims (physical A + JAJ⁻¹: "
          f"{real_dim(torch.stack([x + P.J_conj(x, P.U_MF) for x in carrier]))})")
    lap, ym, hk = P.sector_terms(nab, Phi)
    t4 = float(P.spectral_action(D))
    print(f"Tr D_A⁴ = {t4:.6e} = 4·[(Laplacian + potential)² {float(lap):.4e} + Yang–Mills {float(ym):.4e} + Higgs kinetic {float(hk):.4e}]"
          f"  (rel err {abs(t4 - 4 * float(lap + ym + hk)) / t4:.1e})")
    M = P.U.conj().T @ D
    Pp = torch.diag((torch.diagonal(P.G).real > 0).to(CT))
    print(f"chiral action: ⟨Jξ, D_A η⟩ antisymmetric {torch.allclose(M, -M.T)}, ‖on H⁺‖ = {float((Pp @ M @ Pp).norm()):.3e}")


if __name__ == "__main__":
    main()
