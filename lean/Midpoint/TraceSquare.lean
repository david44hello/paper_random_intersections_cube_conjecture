-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

private lemma spectral_factorization {n : ℕ} (M : Mat n)
    (hM : M.IsHermitian) :
    ∃ U V : Mat n, U * V = 1 ∧ V * U = 1 ∧
      M = U * Matrix.diagonal hM.eigenvalues * V := by
  classical
  let U := hM.eigenvectorUnitary
  refine ⟨(U : Mat n), ((U⁻¹ : _) : Mat n), ?_, ?_, ?_⟩
  · change ((U * U⁻¹ : _) : Mat n) = (1 : Mat n)
    simp
  · change ((U⁻¹ * U : _) : Mat n) = (1 : Mat n)
    simp
  · simpa [U, Function.comp_def, mul_assoc] using hM.spectral_theorem

private lemma trace_sq_of_factorization {n : ℕ}
    (M U V : Mat n) (d : Fin n → ℝ)
    (hUV : U * V = 1) (hVU : V * U = 1)
    (hM : M = U * Matrix.diagonal d * V) :
    Matrix.trace ((M - 1)^2) = ∑ i, (d i - 1)^2 := by
  classical
  have hsub :
      M - 1 = U * (Matrix.diagonal d - 1) * V := by
    rw [hM, mul_sub, sub_mul, mul_one, hUV]
  have hsq :
      (M - 1)^2 = U * (Matrix.diagonal d - 1)^2 * V := by
    calc
      (M - 1)^2 =
          (U * (Matrix.diagonal d - 1) * V) *
            (U * (Matrix.diagonal d - 1) * V) := by
        rw [hsub, pow_two]
      _ = U * (Matrix.diagonal d - 1) * (V * U) *
          (Matrix.diagonal d - 1) * V := by
        simp only [mul_assoc]
      _ = U * (Matrix.diagonal d - 1)^2 * V := by
        rw [hVU]
        simp only [mul_one, pow_two, mul_assoc]
  have hdiag :
      Matrix.diagonal d - (1 : Mat n) =
        Matrix.diagonal (fun i => d i - 1) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  calc
    Matrix.trace ((M - 1)^2) =
        Matrix.trace (U * (Matrix.diagonal d - 1)^2 * V) := by
      rw [hsq]
    _ = Matrix.trace ((V * U) * (Matrix.diagonal d - 1)^2) := by
      rw [Matrix.trace_mul_comm (U * (Matrix.diagonal d - 1)^2) V]
      simp only [mul_assoc]
    _ = Matrix.trace ((Matrix.diagonal d - 1)^2) := by
      rw [hVU, one_mul]
    _ = ∑ i, (d i - 1)^2 := by
      rw [hdiag, pow_two]
      simp [Matrix.trace, pow_two]

theorem trace_sq {n : ℕ} (M : Mat n) (hM : M.PosDef) :
    Matrix.trace ((M - 1)^2) = ∑ i, (hM.1.eigenvalues i - 1)^2 := by
  obtain ⟨U, V, hUV, hVU, hdiag⟩ := spectral_factorization M hM.1
  exact trace_sq_of_factorization M U V hM.1.eigenvalues hUV hVU hdiag

end Midpoint
