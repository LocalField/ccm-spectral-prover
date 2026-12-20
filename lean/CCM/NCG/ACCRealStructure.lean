import CCM.NCG.PatiSalamCut

/-! # `J` on all of `ACC`: the left action conjugates to the right action

Mukhanov note §2(c), owed since 12-09: in `PatiSalamCut.lean`, `M₂(ℍ)` acts on the weak rows of particles and `M₄(ℂ)`
on antiparticles, and `J` exchanges particles and antiparticles. That matches Chamseddine–Connes–Mukhanov's `H(+)`
(where `C₊` acts) and `H(−)` (where `C₋` acts), exchanged by `J`. `bimodRPS_embedPS` covered only the embedded `A_F`;
this file states it for all of `ACC`.

* `quatM2_star`, `m2hMat_star`: the quaternionic representation intertwines `star` with conjugate transpose.
  (`CCM.Fuzzy.quatM2_star` in `Fuzzy/OrderOne.lean` states the same; this copy keeps the file off the fuzzy model.
  A file that opens both namespaces and imports both gets an ambiguous name.)
* `bimodRCC`: `ACC`'s right action, `M₄(ℂ)` on the right of particles and `M₂(ℍ)` on the right of antiparticles.
* ★ `swapJ_bimodLCC`: `J ∘ π_CC(a) ∘ J⁻¹ = π°_CC(a*)` for every `a ∈ ACC` (`J = swapJ`, an involution, so `J⁻¹ = J`).
  In particular `J` carries the `M₄(ℂ)` action on antiparticles to the right action on particles.
* `bimodRCC_eq_bimodRPS`: on block-diagonal `Q` it is the Pati–Salam right action, as `bimodLCC_eq_bimodLPS` is for
  the left.
* `commute_bimodLCC_bimodRCC` (12-16 review): order zero on all of `ACC`, the first relation in CCMu's §3.4 list
  (`C` commutes with `JCJ⁻¹`). Order **one** on `ACC` fails with `diracCCM` (`orderOne_selects_AF`;
  `CCM.Fuzzy.not_isOrderOnePSOn_bMinusL` for the B−L direction).
-/

namespace Compatibility.NCG

open Matrix
open scoped Quaternion

theorem quatM2_star (q : Quaternion ℝ) : quatM2 (star q) = (quatM2 q)ᴴ := by
  rw [quatM2_apply, quatM2_apply]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qI, qJ, qK, Matrix.algebraMap_eq_diagonal, Matrix.conjTranspose_apply]

theorem quatM2_star_apply (q : Quaternion ℝ) (r c : Fin 2) : quatM2 (star q) r c = star (quatM2 q c r) := by
  rw [quatM2_star, Matrix.conjTranspose_apply]

theorem m2hMat_star (Q : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) : m2hMat (star Q) = (m2hMat Q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m2hMat, Matrix.star_apply, quatM2_star_apply, Matrix.conjTranspose_apply]

/-- `ACC`'s right action: `M₄(ℂ)` on the right of particles, `M₂(ℍ)` on the right of antiparticles. -/
noncomputable def bimodRCC (a : ACC) : HFGen →ₗ[ℝ] HFGen :=
  prodEnd (R_op (R := ℝ) a.2) (R_op (R := ℝ) (m2hMat a.1))

/-- ★ **`J` conjugates `ACC`'s left action to its right action**, for all of `ACC`. -/
theorem swapJ_bimodLCC (a : ACC) : swapJ ∘ₗ bimodLCC a ∘ₗ swapJ = bimodRCC (star a) := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_
  · show (a.2 * (p.1)ᴴ)ᴴ = p.1 * (star a).2
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Prod.snd_star, Matrix.star_eq_conjTranspose]
  · show (m2hMat a.1 * (p.2)ᴴ)ᴴ = p.2 * m2hMat (star a).1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Prod.fst_star, m2hMat_star]

/-- On block-diagonal `Q`, `ACC`'s right action is the Pati–Salam one. -/
theorem bimodRCC_eq_bimodRPS (a : ACC) (h01 : a.1 0 1 = 0) (h10 : a.1 1 0 = 0) :
    bimodRCC a = bimodRPS (psOfCC a) := by
  have h : m2hMat a.1 = weakPSMat (quatM2 (a.1 0 0)) (quatM2 (a.1 1 1)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2hMat, weakPSMat, h01, h10]
  simp only [bimodRCC, bimodRPS, psOfCC, h]

/-- Order zero on all of `ACC`: the left action commutes with the right action. -/
theorem commute_bimodLCC_bimodRCC (a b : ACC) : Commute (bimodLCC a) (bimodRCC b) := by
  refine LinearMap.ext fun p => Prod.ext ?_ ?_ <;>
    simp [bimodLCC, bimodRCC, L, R_op, Matrix.mul_assoc]

end Compatibility.NCG
