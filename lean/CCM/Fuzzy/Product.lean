import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

/-!
# Products of even real spectral data, in matrix form (link 5)

An even real "triple datum" on a finite index type: a Dirac matrix `D`, a grading `G`, and a real structure
`J = U ∘ conj` (antilinear, stored as the unitary part `U`), with KO signs `J² = ε`, `JD = ε′DJ`, `JG = ε″GJ`, and `U` unitary.
In matrix form `J X J⁻¹ = U X̄ U⁻¹`, so `JD = ε′DJ` reads `U D̄ = ε′ D U`.

`RealEvenData.prod`: the product `D = D_B ⊗ 1 + G_B ⊗ D_F`, `G = G_B ⊗ G_F`, `U = U_B ⊗ U_F` is again such a
datum, with `ε = ε_B ε_F`, `ε′ = ε′_B`, `ε″ = ε″_B ε″_F`, provided `ε″_B ε′_F = ε′_B`. Uniform in the index
types: no size enters.
-/

open Matrix
open scoped Kronecker

namespace CCM.Fuzzy

/-- Entrywise complex conjugate. -/
abbrev conjM {ι κ : Type*} (A : Matrix ι κ ℂ) : Matrix ι κ ℂ := A.map star

theorem conjM_kronecker {ι κ μ ν : Type*} (A : Matrix ι κ ℂ) (B : Matrix μ ν ℂ) :
    conjM (A ⊗ₖ B) = conjM A ⊗ₖ conjM B := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerMap_apply, mul_comm]

theorem conjM_add {ι κ : Type*} (A B : Matrix ι κ ℂ) : conjM (A + B) = conjM A + conjM B := by
  ext; simp
theorem conjM_one {ι : Type*} [DecidableEq ι] : conjM (1 : Matrix ι ι ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- An even real spectral datum in matrix form. -/
structure RealEvenData (ι : Type*) [Fintype ι] [DecidableEq ι] where
  D : Matrix ι ι ℂ
  G : Matrix ι ι ℂ
  U : Matrix ι ι ℂ
  ε : ℂ
  ε' : ℂ
  ε'' : ℂ
  D_herm : Dᴴ = D
  G_herm : Gᴴ = G
  G_sq : G * G = 1
  odd : G * D + D * G = 0
  J_D : U * conjM D = ε' • (D * U)
  J_G : U * conjM G = ε'' • (G * U)
  J_sq : U * conjM U = ε • 1
  U_unit : Uᴴ * U = 1

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- ★ **Products of even real data.** `D = D_B ⊗ 1 + G_B ⊗ D_F`, `G = G_B ⊗ G_F`, `J = J_B ⊗ J_F`. -/
def RealEvenData.prod (B : RealEvenData ι) (F : RealEvenData κ) (hs : B.ε'' * F.ε' = B.ε') :
    RealEvenData (ι × κ) where
  D := B.D ⊗ₖ (1 : Matrix κ κ ℂ) + B.G ⊗ₖ F.D
  G := B.G ⊗ₖ F.G
  U := B.U ⊗ₖ F.U
  ε := B.ε * F.ε
  ε' := B.ε'
  ε'' := B.ε'' * F.ε''
  D_herm := by
    rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, B.D_herm, B.G_herm, F.D_herm,
      conjTranspose_one]
  G_herm := by rw [conjTranspose_kronecker, B.G_herm, F.G_herm]
  G_sq := by rw [← mul_kronecker_mul, B.G_sq, F.G_sq, one_kronecker_one]
  odd := by
    rw [mul_add, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      B.G_sq, Matrix.mul_one, Matrix.one_mul]
    calc (B.G * B.D) ⊗ₖ F.G + (1 : Matrix ι ι ℂ) ⊗ₖ (F.G * F.D) +
          ((B.D * B.G) ⊗ₖ F.G + (1 : Matrix ι ι ℂ) ⊗ₖ (F.D * F.G))
        = (B.G * B.D + B.D * B.G) ⊗ₖ F.G + (1 : Matrix ι ι ℂ) ⊗ₖ (F.G * F.D + F.D * F.G) := by
          rw [add_kronecker, kronecker_add]; abel
      _ = 0 := by rw [B.odd, F.odd, zero_kronecker, kronecker_zero, add_zero]
  J_D := by
    have hB := B.J_D; have hG := B.J_G; have hF := F.J_D
    rw [conjM_add, conjM_kronecker, conjM_kronecker, conjM_one, mul_add, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hB, hG, hF, Matrix.mul_one, smul_kronecker, smul_kronecker, kronecker_smul,
      smul_smul, hs, add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, smul_add]
  J_G := by
    rw [conjM_kronecker, ← mul_kronecker_mul, B.J_G, F.J_G, smul_kronecker, kronecker_smul, smul_smul,
      ← mul_kronecker_mul]
  J_sq := by
    rw [conjM_kronecker, ← mul_kronecker_mul, B.J_sq, F.J_sq, smul_kronecker, kronecker_smul, smul_smul,
      one_kronecker_one]
  U_unit := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, B.U_unit, F.U_unit, one_kronecker_one]

end CCM.Fuzzy
