-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem sparse_log_pivot {d c g M : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hc : c ≤ 3) (hl : d^2 ≤ g) (hu : g ≤ c) (hc' : c-1 ≤ 5*(1-d))
    (hM : 1 ≤ M) (hg : c-g ≤ M*(1-d)^(3/2:ℝ)) :
    d*(c-1-Real.log g) ≤ (M+200)*(1-d)^(3/2:ℝ) := by
  have hp : 0 < g := (pow_pos hd _).trans_le hl
  have hs : 0 ≤ 1-d := sub_nonneg.mpr hd'
  have h₂ : (1-d)^2 ≤ (1-d)^(3/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hs (by linarith) (by norm_num) (by norm_num)
  have hn : 0 ≤ (1-d)^(3/2:ℝ) := by positivity
  rcases le_total (1/2) d with h|h
  · have h₁ : 1/4 ≤ g := by nlinarith
    have h₃ : (g-1)^2 ≤ (5*(1-d))^2 := by
      rw [← sq_abs (g-1)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
        ⟨by nlinarith [sq_nonneg (d-1)],by linarith⟩) 2
    have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at ht
    have hx := mul_le_mul_of_nonneg_left ht hp.le
    rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hx
    have he : 0 ≤ g-1-Real.log g := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hp)
    have hq : g-1-Real.log g ≤ 100*(1-d)^(3/2:ℝ) := by
      linarith only [hx,h₃,h₂,mul_le_mul_of_nonneg_right h₁ he]
    exact (mul_le_of_le_one_left (show 0 ≤ c-1-Real.log g by linarith) hd').trans
      (by linarith only [hq,hg,hn])
  have ht := Real.log_le_log (pow_pos hd _) hl
  rw [Real.log_pow] at ht
  push_cast at ht
  have hv := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at hv
  have hh := mul_le_mul_of_nonneg_left hv hd.le
  rw [mul_sub,mul_inv_cancel₀ hd.ne'] at hh
  have h₃ : 1/4 ≤ (1-d)^(3/2:ℝ) := by nlinarith
  linarith only [h₃,hh,mul_le_mul_of_nonneg_left ht hd.le,
    mul_le_mul_of_nonneg_left hc hd.le,mul_le_mul_of_nonneg_right hM hn]

end Midpoint
