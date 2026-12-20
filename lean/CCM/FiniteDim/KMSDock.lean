import CCM.FiniteDim.Gibbs
import CCM.KMS.EpsKMS

/-! # KMSDock — the constructed Gibbs state satisfies the window certificate exactly

Design: `Formalization/Concept_Maps/FiniteDim_TomitaUmegaki_Map.md` §1 (T2 docking corollary).

`KMSWindow.IsEpsKMSOn` certifies an ε-defect **relative to a declared twist**; its §2 honesty
note defers "identify the declared twist with a genuine modular flow" to the `KMSBridge` step.
This file closes that gap at one honest instance: for the Gibbs state the twist *is* the modular
endpoint by construction (`FiniteDim.modularConj`), and the defect is **exactly zero on every
window** — not small, zero. `IsEpsKMSOn.slack` then gives every `ε ≥ 0` and `IsEpsKMSOn.mono`
every subwindow, so the certificate machinery consumes the constructed state unchanged.

`[G]` The ε here is `0` by *proof*, never by vacuity: `IsEpsKMSOn` is a bound on a norm, so
`ε = 0` is the strongest possible reading, and `Gibbs.gibbs_trace_kms` is what discharges it.

Kept separate from `Gibbs.lean` so that the matrix layer stays free of the `Enclosures` /
`FiniteSpectral` import cost — `Gibbs.lean` is the fast-iteration file, this is the interface.
-/

namespace Compatibility.FiniteDim

open Matrix Compatibility.HarmonicMaass

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The window certificate is satisfied exactly (`ε = 0`) by the constructed twist, on every
window.** This is the de-stub of `KMSWindow`'s declared twist at the finite-dimensional
instance: `modularConj (gibbs hH β)` is the modular endpoint `σ_{−i}` of the state
`Tr(gibbs ·)`, and the KMS defect against it vanishes identically. -/
theorem gibbs_isEpsKMSOn_zero [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (W : Finset (Matrix n n ℂ)) :
    KMSWindow.IsEpsKMSOn (stateOf (gibbs hH β)) (modularConj (gibbs hH β)) W 0 := by
  intro a _ b _
  rw [gibbs_trace_kms hH β a b, sub_self, norm_zero]

/-- Every tolerance is met, for free. -/
theorem gibbs_isEpsKMSOn [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (β : ℝ)
    (W : Finset (Matrix n n ℂ)) {ε : ℝ} (hε : 0 ≤ ε) :
    KMSWindow.IsEpsKMSOn (stateOf (gibbs hH β)) (modularConj (gibbs hH β)) W ε :=
  (gibbs_isEpsKMSOn_zero hH β W).slack hε

end Compatibility.FiniteDim
