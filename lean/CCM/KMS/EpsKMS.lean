import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# ε-KMS on a finite window

Split out of `Compatibility/HarmonicMaass/KMSWindow.lean` (agent-workspace, Goedel-Prover
`51fe846`). Only the predicate and its three generic lemmas are carried. The `Cert` bundle that
ties it to the mock-modular `FiniteSpectral.Witness` and the Hecke window stays behind: the CCM
triple does not use it. The namespace is inherited unchanged so declaration names (and the
Python correspondence tests that cite them) still match; see `PROVENANCE.md`.
-/

namespace Compatibility.HarmonicMaass.KMSWindow

/-- **ε-KMS on a finite window**: the twisted-commutation defect is bounded by `ε` on every pair
drawn from the window. Quantitative by construction, so never vacuously `True`. -/
def IsEpsKMSOn {A : Type*} [Mul A] (φ : A → ℂ) (σβ : A → A) (W : Finset A) (ε : ℝ) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, ‖φ (a * b) - φ (b * σβ a)‖ ≤ ε

/-- Monotonicity: a smaller window inherits any ε-KMS bound. -/
theorem IsEpsKMSOn.mono {A : Type*} [Mul A] {φ : A → ℂ} {σβ : A → A} {W W' : Finset A}
    {ε : ℝ} (h : IsEpsKMSOn φ σβ W ε) (hsub : W' ⊆ W) : IsEpsKMSOn φ σβ W' ε :=
  fun a ha b hb => h a (hsub ha) b (hsub hb)

/-- Slackening: an ε-KMS bound is also an ε'-KMS bound for any `ε' ≥ ε`. -/
theorem IsEpsKMSOn.slack {A : Type*} [Mul A] {φ : A → ℂ} {σβ : A → A} {W : Finset A}
    {ε ε' : ℝ} (h : IsEpsKMSOn φ σβ W ε) (hle : ε ≤ ε') : IsEpsKMSOn φ σβ W ε' :=
  fun a ha b hb => le_trans (h a ha b hb) hle

/-- A refinement chain of ε-KMS bounds with defects `ε r → 0` gives the exact (zero-defect) KMS
condition on the window. -/
theorem isEpsKMSOn_zero_of_tendsto {A : Type*} [Mul A] {φ : A → ℂ} {σβ : A → A} {W : Finset A}
    {ε : ℕ → ℝ} (hlim : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hchain : ∀ r, IsEpsKMSOn φ σβ W (ε r)) :
    IsEpsKMSOn φ σβ W 0 := by
  intro a ha b hb
  exact ge_of_tendsto' hlim (fun r => hchain r a ha b hb)

end Compatibility.HarmonicMaass.KMSWindow
