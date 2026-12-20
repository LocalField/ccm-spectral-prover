"""The finite spectral triple as a differentiable object, and the Lean-defined functionals on it.

Every function below mirrors a named Lean declaration and says which one. The certificates are
these functionals, evaluated exactly in float64. They are what the recurrence is *measured* by
(FiniteDim_Model_Construction §10).

  D = Σ θᵢ Dᵢ on HFGen, Dᵢ spanning D(Y)    NCG/CCMDirac.lean (diracCCM is one point), build plan §2e
  (block spaces: D = mk4 0 B Bᵀ 0)           NCG/Doubling.lean mk4 (regression only)
  H = D²                                    FiniteDim_Model_Construction §2, §2a
  gibbs, Z                                  FiniteDim/Gibbs.lean
  energy, vnEntropy, umegaki, freeEnergy    FiniteDim/Umegaki.lean
  stateOf, modularConj                      FiniteDim/Gibbs.lean
  hamFlow at w = −iβ                        FiniteDim/ModularFlow.lean (= modularConj (gibbs) by
                                            modularFlow_gibbs_eq_hamFlow)
  IsEpsKMSOn                                HarmonicMaass/KMSWindow.lean

Numerics: float64 throughout. Exponentials use matrix_exp, never eigh: H's nonzero spectrum is
always degenerate (paired by D's symmetric spectrum; on D(Y) also by ℂ-linearity and colour), which
makes eigh's backward singular everywhere. eigvalsh
appears only under no_grad, for a scalar stabilising shift that cancels exactly.
"""
import numpy as np
import torch
import torch.nn as nn

from . import admissible

DTYPE = torch.float64


def _eye_like(M: torch.Tensor) -> torch.Tensor:
    return torch.eye(M.shape[-1], dtype=M.dtype, device=M.device).expand_as(M)


def _tr(M: torch.Tensor) -> torch.Tensor:
    return M.diagonal(dim1=-2, dim2=-1).sum(-1)


@torch.no_grad()
def _spectral_edge(M: torch.Tensor, largest: bool) -> torch.Tensor:
    """λ_max or λ_min of a symmetric matrix, detached. Used only as a shift that cancels."""
    w = torch.linalg.eigvalsh(M)
    return (w[..., -1] if largest else w[..., 0]).detach()


class AdmissibleDirac(nn.Module):
    """θ ↦ D(θ) = Σ θᵢ Dᵢ over the admissible space (default "ccm": D(Y) ≅ ℝ¹⁰, 10 parameters).

    Admissible by construction: every D in the image satisfies exactly the conditions that cut out
    the basis. For "ccm" that is the full CCM set (self-adjoint, ℂ-linear, odd for Γm, JD = DJ,
    [D, π(ℂ_F)] = 0, CCM order-one), §2e. The block spaces ("mixed", "shipped") build
    D = mk4 0 B Bᵀ 0 from blocks, unchanged, for regression only.
    """

    def __init__(self, data: dict | None = None, init_scale: float = 0.1, seed: int = 0,
                 space: str = "ccm", window: "str | np.ndarray | None" = None):
        super().__init__()
        data = admissible.load(space) if data is None else data
        self.space = admissible.space_of(data)
        self.grading = str(data["grading"])
        if isinstance(window, np.ndarray):                                  # an explicit window, e.g. W₁ (§10c)
            self.window, ops = "explicit", window
        else:
            self.window = window or ("pi" if "pi" in data else "tree")
            ops = admissible.window_operators(data, self.window)
        if "blocks" in data:
            self.register_buffer("E", torch.as_tensor(data["blocks"], dtype=DTYPE))
        else:
            self.E = None
        self.register_buffer("basis", torch.as_tensor(admissible.dirac_basis(data), dtype=DTYPE))
        self.register_buffer("Gamma", torch.as_tensor(admissible.grading_matrix(data), dtype=DTYPE))
        self.register_buffer("J", torch.as_tensor(admissible.swapJ_matrix(data), dtype=DTYPE))
        self.register_buffer("W", torch.as_tensor(ops, dtype=DTYPE))
        self.register_buffer("G", torch.as_tensor(admissible.pairing(data), dtype=DTYPE))
        gen = torch.Generator().manual_seed(seed)
        self.theta = nn.Parameter(init_scale * torch.randn(self.dim, generator=gen, dtype=DTYPE))

    @property
    def dim(self) -> int:
        return self.basis.shape[0]

    def block(self, theta: torch.Tensor | None = None) -> torch.Tensor:
        if self.E is None:
            raise AttributeError(f"space {self.space!r} has full operators, not off-diagonal blocks")
        theta = self.theta if theta is None else theta
        return torch.einsum("...i,iab->...ab", theta, self.E)

    def forward(self, theta: torch.Tensor | None = None) -> torch.Tensor:
        if self.E is not None:
            return dirac_from_block(self.block(theta))
        theta = self.theta if theta is None else theta
        return torch.einsum("...i,iab->...ab", theta, self.basis)


def dirac_from_block(B: torch.Tensor) -> torch.Tensor:
    """mk4 0 B Bᵀ 0. (The witness convention mk4 0 B B 0 is self-adjoint only for symmetric B.)"""
    Z = torch.zeros_like(B)
    top = torch.cat([Z, B], dim=-1)
    bottom = torch.cat([B.transpose(-1, -2), Z], dim=-1)
    return torch.cat([top, bottom], dim=-2)


def hamiltonian(D: torch.Tensor) -> torch.Tensor:
    """H = D²: Hermitian PSD for every admissible θ (§2a). On the block spaces H = diag(BBᵀ, BᵀB)."""
    return D @ D


def log_partition(H: torch.Tensor, beta: float) -> torch.Tensor:
    """log Z(β) = log Tr e^{−βH}   (Gibbs.Z). Shifted by λ_min(H), which cancels exactly."""
    c = _spectral_edge(H, largest=False)
    shifted = torch.linalg.matrix_exp(-beta * (H - c[..., None, None] * _eye_like(H)))
    return torch.log(_tr(shifted)) - beta * c


def gibbs(H: torch.Tensor, beta: float) -> tuple[torch.Tensor, torch.Tensor]:
    """(ρ_β, log ρ_β) with ρ_β = e^{−βH}/Z   (Gibbs.gibbs; matLog_gibbs gives the log exactly)."""
    logZ = log_partition(H, beta)
    log_sigma = -beta * H - logZ[..., None, None] * _eye_like(H)
    return torch.linalg.matrix_exp(log_sigma), log_sigma


def free_energy(H: torch.Tensor, beta: float) -> torch.Tensor:
    """F_β = −(1/β) log Z   (Umegaki.freeEnergy)."""
    return -log_partition(H, beta) / beta


def energy(rho: torch.Tensor, H: torch.Tensor) -> torch.Tensor:
    """E(ρ) = Tr ρH   (Umegaki.energy)."""
    return _tr(rho @ H)


def vn_entropy(rho: torch.Tensor, log_rho: torch.Tensor) -> torch.Tensor:
    """S(ρ) = −Tr ρ log ρ   (Umegaki.vnEntropy). log ρ is supplied exactly, never via a matrix log."""
    return -_tr(rho @ log_rho)


def umegaki(rho: torch.Tensor, log_rho: torch.Tensor, log_sigma: torch.Tensor) -> torch.Tensor:
    """S(ρ‖σ) = Tr ρ(log ρ − log σ)   (Umegaki.umegaki)."""
    return _tr(rho @ (log_rho - log_sigma))


def free_energy_gap(rho, log_rho, H, beta) -> torch.Tensor:
    """E(ρ) − S(ρ)/β − F_β. ≥ 0 by freeEnergy_le_of_state; = 0 iff ρ = gibbs (freeEnergy_eq_iff_gibbs)."""
    return energy(rho, H) - vn_entropy(rho, log_rho) / beta - free_energy(H, beta)


def modular_endpoint(H: torch.Tensor, beta: float, a: torch.Tensor) -> torch.Tensor:
    """σ(a) = e^{−βH} a e^{βH}: hamFlow at w = −iβ, which equals modularConj (gibbs H β)
    (modularFlow_gibbs_eq_hamFlow). The normalisation Z cancels, and so does the shift c."""
    c = 0.5 * (_spectral_edge(H, largest=False) + _spectral_edge(H, largest=True))
    Hc = H - c[..., None, None] * _eye_like(H)
    left = torch.linalg.matrix_exp(-beta * Hc)
    right = torch.linalg.matrix_exp(beta * Hc)
    return left.unsqueeze(-3) @ a @ right.unsqueeze(-3)


def kms_defect_matrix(rho: torch.Tensor, H: torch.Tensor, beta: float, W: torch.Tensor) -> torch.Tensor:
    """[a, b] ↦ Tr ρab − Tr ρ b σ(a) over the window W: the quantity IsEpsKMSOn bounds."""
    rho_W = rho.unsqueeze(-3) @ W                                       # ρ·w for each w ∈ W
    sigma_W = modular_endpoint(H, beta, W)                              # σ(w)
    lhs = torch.einsum("...aij,bji->...ab", rho_W, W)                   # Tr ρ a b
    rhs = torch.einsum("...bij,...aji->...ab", rho_W, sigma_W)          # Tr ρ b σ(a)
    return lhs - rhs


def kms_defect(rho: torch.Tensor, H: torch.Tensor, beta: float, W: torch.Tensor) -> torch.Tensor:
    """The smallest ε with IsEpsKMSOn (Tr ρ ·) σ W ε:  max_{a,b∈W} |Tr ρab − Tr ρ b σ(a)|.

    Exactly 0 at ρ = gibbs H β, on every window (KMSDock.gibbs_isEpsKMSOn_zero).
    """
    return kms_defect_matrix(rho, H, beta, W).abs().amax(dim=(-2, -1))


def twisted_pairing_logs(theta: torch.Tensor, G: torch.Tensor, tol: float = 1e-9) -> dict:
    """§7 logs: Q(θ) = θᵀGθ = ½ tr J₀DJ₀D (J₀ the plain swap, not swapJ; = tr B² on the block spaces)
    and the part of θ it sees. The radical is ker G (38-dim on "shipped"). Pre-registered against
    ISOTROPY: Q = 0 with θ off the radical.
    """
    with torch.no_grad():
        w, V = torch.linalg.eigh(G)
        seen = V[:, w.abs() > tol]                                     # range of G
        th = theta.detach()
        return {"Q": float(th @ G @ th),
                "off_radical_norm": float((seen.T @ th).norm()),
                "theta_norm": float(th.norm())}


@torch.no_grad()
def exactness_report(D: torch.Tensor, Gamma: torch.Tensor) -> dict:
    """Per-step assertions: D = Dᵀ, odd for the grading (ΓD + DΓ = 0), H = Hᵀ ⪰ 0, spectrum paired."""
    H = D @ D
    w = torch.linalg.eigvalsh(H)
    return {"self_adjoint": float((D - D.transpose(-1, -2)).abs().max()),
            "odd": float((Gamma @ D + D @ Gamma).abs().max()),
            "H_symmetric": float((H - H.transpose(-1, -2)).abs().max()),
            "H_min_eig": float(w.min()),
            "D_eigs": torch.linalg.eigvalsh(D).cpu().numpy()}


def as_numpy(x) -> np.ndarray:
    return x.detach().cpu().numpy() if torch.is_tensor(x) else np.asarray(x)
