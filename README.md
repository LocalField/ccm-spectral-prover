# ccm-spectral-prover

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25644672.svg)](https://doi.org/10.5281/zenodo.25644672)

The finite spectral triple of the Standard Model (Chamseddine–Connes–Marcolli), for one generation, in Lean 4 and in
PyTorch. The repository also builds its product with a fuzzy (0,4) geometry (Barrett).

- **Lean** defines the triple and proves its properties.
- **PyTorch** gives the same triple as a differentiable object: ten real parameters θ, and a Dirac operator D(θ).
- **The link** is a theorem: an operator satisfies the Chamseddine–Connes–Marcolli conditions if and only if it is D(θ)
  for some θ ∈ ℝ¹⁰.

```lean
theorem isCCMDirac_iff_modelOp (D : HFGen →ₗ[ℝ] HFGen) :
    IsCCMDirac D ↔ ∃ θ : Fin 10 → ℝ, D = modelOp θ
```

Lean 4.29.1, Mathlib v4.29.1. No `sorry`, and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## The finite triple

| | definition | Lean |
|---|---|---|
| algebra | A_F = ℂ ⊕ ℍ ⊕ M₃(ℂ), elements (λ, q, m) | `AFinite` |
| space | H_F = M₄(ℂ) ⊕ M₄(ℂ), particles and antiparticles, 32 complex dimensions | `HFGen` |
| left action π | multiply on the left by diag(q, λ, λ̄) on particles, by diag(λ, m) on antiparticles | `bimodLCCM` |
| right action π° | multiply on the right by diag(λ, m) on particles, by diag(q, λ, λ̄) on antiparticles | `bimodRCCM` |
| real structure J | (x, y) ↦ (y*, x*) | `swapJ` |
| grading γ | x ↦ χx on particles, y ↦ −yχ on antiparticles, χ = diag(1, 1, −1, −1) | `gammaMixGen` |
| Dirac operator | D(Y), with couplings Y = (Y_ν, Y_e, Y_u, Y_d, Y_R) ∈ ℂ⁵ | `diracY`, `modelOp` |

`IsCCMDirac D` is the conjunction of six conditions: D is self-adjoint, is ℂ-linear, anticommutes with γ, commutes with
J, commutes with the subalgebra ℂ_F = {(λ, λ, 0)}, and satisfies order one, [[D, π(a)], π°(b)] = 0.

## The fuzzy product

For a matrix size N, anti-Hermitian N × N matrices L₁, …, L₄ and θ ∈ ℝ¹⁰, the product acts on ℂ⁴ ⊗ M_N(ℂ) ⊗ H_F:

    D = Σ_μ γ^μ ⊗ [L_μ, ·] ⊗ 1 + γ_B ⊗ 1 ⊗ D(θ)

It is an even real spectral triple of KO-dimension 2 for every N, L and θ (`CCM.Fuzzy.fuzzyModel`). The algebra is
M_N(ℂ) ⊗ A_F, or M_N(ℝ) ⊗ A_F in the real form. Inner fluctuations, gauge covariance and the action
Tr D⁴ + g Tr D² are in Lean for both.

## Build

**Lean.** Install [elan](https://github.com/leanprover/elan). The Mathlib cache takes about 7 GB of disk. After it
downloads, the first `lake build` took 28 minutes on a GitHub runner.

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean      # checks the axioms of every theorem listed in CLAIMS.md
cd ..
```

**Python.** Python 3.12; a CPU is enough.

```bash
uv venv --python 3.12 .venv
uv pip install --python .venv/bin/python -r requirements.txt \
  --index-url https://download.pytorch.org/whl/cpu --extra-index-url https://pypi.org/simple
(cd model && ../.venv/bin/python -m pytest spectral/test_spectral.py -q)
.venv/bin/python -m pytest harness/test_verdict.py -q      # needs the Lean build
```

## Use

**In Python.** Start the interpreter in `model/` (`cd model && ../.venv/bin/python`):

```python
import torch
from spectral.triple import AdmissibleDirac, hamiltonian, gibbs
from spectral.fuzzy import FuzzyProduct

F = AdmissibleDirac()                          # F.theta ∈ ℝ¹⁰ is the trainable parameter
D = F()                                        # D(θ), a 64 × 64 real matrix
rho, log_rho = gibbs(hamiltonian(D), beta=1.0)

P = FuzzyProduct(N=2, real=True)               # M_2(ℝ) ⊗ A_F
gen = torch.Generator().manual_seed(0)
L = [P.random_L(gen) for _ in range(4)]
S = P.spectral_action(P.dirac(L, F.theta), g=-2.0)     # Tr D⁴ + g Tr D²
S.backward()                                   # the gradient is in F.theta.grad
```

**In Lean**, from `lean/`:

```lean
import CCM
open Compatibility.NCG

example (θ : Fin 10 → ℝ) : IsCCMDirac (modelOp θ) := isCCMDirac_modelOp θ
```

**Checking a saved θ in the kernel**, from the repository root:

```bash
python3 -m harness.verdict membership --theta 1/2,0,0,1,0,0,0,0,0,1
```

This writes a Lean file that states the claim at that exact rational θ, has Lean check it, and saves the file with a
JSON record in `state/verdicts/`. The theorem holds for every θ, so the check confirms the record, not a property special
to it.

## What is proved

[`CLAIMS.md`](CLAIMS.md) lists every claim with its Lean names and tests. In outline:

- the classification of Dirac operators above, and their moduli: five real numbers, the absolute values of the couplings;
- Umegaki relative entropy as a genuine divergence (`umegaki_nonneg`, `umegaki_eq_zero_iff`), and the Gibbs state as the
  proved unique minimiser of the free energy (`freeEnergy_eq_iff_gibbs`) and the unique KMS state (`kms_unique`);
- the cuts from M₂(ℍ) ⊕ M₄(ℂ) to the Pati–Salam algebra (by the grading) and then to A_F (by order one);
- the failure of orientability, K₀(A_F) ≅ ℤ³ and the Poincaré duality pairing;
- hypercharges, electric charges, the gauge group and the subgroup that D(Y) leaves unbroken;
- for the fuzzy product: KO-dimension, order one, fluctuations, gauge covariance, and the dimensions of the gauge and
  Higgs spaces, for every N.

The finite triple has one generation, and nothing here is a physical prediction.

## Layout

| path | contents |
|---|---|
| `lean/CCM/NCG/` | the finite triple |
| `lean/CCM/Fuzzy/` | the fuzzy product |
| `lean/CCM/FiniteDim/`, `lean/CCM/KMS/` | Gibbs and KMS states, relative entropy |
| `model/spectral/` | the PyTorch model: `triple.py` (finite), `fuzzy.py` (product), `dynamics.py` (sampling), `record.py` and `record_real.py` (exact saved states), and tests |
| `computations/` | scripts that compute the ten-dimensional space of Dirac operators the model uses as its basis |
| `harness/` | `verdict.py`, and the generators of the Lean files that hold the model's basis and record format |
| `state/verdicts/` | saved kernel checks |

Lean modules are named `CCM.*`. The finite part's declarations are in the namespaces `Compatibility.NCG` and
`Compatibility.FiniteDim`, and the product's are in `CCM.Fuzzy`.

## References

- A. H. Chamseddine, A. Connes, M. Marcolli, *Gravity and the standard model with neutrino mixing*,
  [hep-th/0610241](https://arxiv.org/abs/hep-th/0610241).
- J. W. Barrett, *Matrix geometries and fuzzy spaces as finite spectral triples*,
  [arXiv:1502.05383](https://arxiv.org/abs/1502.05383).
- J. W. Barrett, L. Glaser, *Monte Carlo simulations of random non-commutative geometries*,
  [arXiv:1510.01377](https://arxiv.org/abs/1510.01377).
- C. I. Pérez-Sánchez, *On multimatrix models motivated by random noncommutative geometry II: A Yang–Mills–Higgs matrix
  model*, [arXiv:2105.01025](https://arxiv.org/abs/2105.01025).

How the code was written: [`PROVENANCE.md`](PROVENANCE.md). To cite it: [`CITATION.cff`](CITATION.cff), DOI
[10.5281/zenodo.25644672](https://doi.org/10.5281/zenodo.25644672) (all versions) or
[10.5281/zenodo.25644673](https://doi.org/10.5281/zenodo.25644673) (v0.1.0). License: Apache 2.0.

Contact: Brody, [Brody01728@gmail.com](mailto:Brody01728@gmail.com), ORCID
[0009-0007-8604-5996](https://orcid.org/0009-0007-8604-5996).
