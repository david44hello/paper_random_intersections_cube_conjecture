-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SpectralDelta
public import Midpoint.MidpointAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem weighted_identity (hK : Body K) (hq : K ⊆ cube n) :
    (1-loss K) * G K - firstOrder K =
    (1-loss K) * deltaMatrix (eventMatrix K) +
      2 * ((1-loss K) * Real.log (1-loss K) + loss K) := by
  have he : (cov (unif K)).trace =
      ∑ i, (RadialGap.cov_posDef hK).1.eigenvalues i := by
    simpa using (RadialGap.cov_posDef hK).1.trace_eq_sum_eigenvalues
  have hl : Real.log (1-loss K) = Real.log (vol K) - n * Real.log 2 := by
    rw [loss, sub_sub_cancel, Real.log_div hK.vol_pos.ne' (by positivity), Real.log_pow]
  have h₁₂ : Real.log (12:ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [firstOrder_formula hK hq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, G, h₁₂, deltaMatrix, event_cov hK hq,
    Matrix.trace_smul, smul_eq_mul, Matrix.det_smul, Fintype.card_fin,
    Real.log_mul (by positivity) (RadialGap.cov_posDef hK).det_pos.ne', Real.log_pow, hl, he]
  unfold scaledEig
  rw [← Finset.mul_sum]
  ring

theorem scalar_weighted {p : ℝ} (hp : p < 1) :
    0 ≤ (1-p) * Real.log (1-p) + p ∧ (1-p) * Real.log (1-p) + p ≤ p^2 := by
  have hd := sub_pos.mpr hp
  have hb := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hd)) hd.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hd.ne'] at hb
  constructor
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) hd.le]

/-- An absolute constant for every dimension. The size here is deliberately coarse. -/
theorem weighted_remainder : WeightedRemainder 1000000000000000002 := by
  intro n _ K hK hq
  rcases (loss_nonneg hq).eq_or_lt with hz | hp
  · have h := small_linearization hK hq (by simp [← hz])
    simpa [← hz] using h
  have hk : 0 < (Face.μ n).real K := by rw [mass_loss hK hq]; exact sub_pos.mpr (loss_lt_one hK)
  have hδ := mul_nonneg (sub_pos.mpr (loss_lt_one hK)).le (delta_nonneg (event_pos hk))
  obtain ⟨h₀, h₁⟩ := scalar_weighted (loss_lt_one hK)
  have h₂ := pow_le_pow_left₀ hp.le (loss_le_D hp (loss_lt_one hK).le) 2
  rw [weighted_identity hK hq, abs_of_nonneg (by linarith only [hδ,h₀])]
  linarith only [weighted_delta hK hq hp, h₁, h₂]

theorem expansion_from_norm (h : midpointNorm) : Expansion :=
  expansion_of_midpoint_norm (by norm_num) weighted_remainder h

theorem polynomial_from_norm (h : midpointNorm) : PolynomialRange :=
  polynomial_of_expansion (expansion_from_norm h)

end Midpoint
