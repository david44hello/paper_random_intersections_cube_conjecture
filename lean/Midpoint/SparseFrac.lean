-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CenteredLocal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem three_halves {x : ℝ} (hx : 0 ≤ x) : x^(3/2:ℝ) = x*Real.sqrt x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,Real.zero_rpow]
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one h.ne',mul_comm]

theorem frac_power_le {a u t η : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : a*t ≤ u) (he : 0 < η) :
    a*t^(3/2:ℝ) ≤ (4 + 4/η)*u^(3/2:ℝ) + η*(1-a)^(3/2:ℝ) := by
  rw [three_halves ht,three_halves hu,three_halves (sub_nonneg.mpr ha'),← mul_assoc]
  have ht₀ := Real.sqrt_nonneg t
  have hu₀ := Real.sqrt_nonneg u
  have hu₁ := Real.sq_sqrt hu
  have ha₁ := Real.sq_sqrt (sub_nonneg.mpr ha')
  have hs := Real.sqrt_nonneg (1-a)
  have h₁ : 0 ≤ 4/η := by positivity
  rcases le_total (1/2) a with h|h
  · have h₂ : Real.sqrt t ≤ 2*Real.sqrt u := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt ht,mul_pow,hu₁]
      nlinarith
    refine (mul_le_mul hl h₂ ht₀ hu).trans ?_
    have h₃ := mul_nonneg (sub_nonneg.mpr ha') hs
    linarith only [mul_nonneg he.le h₃,mul_nonneg h₁ (mul_nonneg hu hu₀),mul_nonneg hu hu₀]
  have ht₂ : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht'
  have h₂ := mul_le_of_le_one_right (mul_nonneg ha.le ht) ht₂
  have h₃ : 1/2 ≤ Real.sqrt (1-a) := by nlinarith
  have h₄ : 1/4 ≤ (1-a)*Real.sqrt (1-a) := by nlinarith
  by_cases hh : a*t ≤ η/4
  · linarith only [h₂,hh,mul_le_mul_of_nonneg_left h₄ he.le,
      mul_nonneg (show 0 ≤ 4+4/η by positivity) (mul_nonneg hu hu₀)]
  have h₅ : η/4 ≤ Real.sqrt u := by
    have h₆ := mul_le_of_le_one_right ha.le ht'
    apply le_of_sq_le_sq _ hu₀
    rw [hu₁]
    nlinarith
  have h₆ : 1 ≤ 4/η*Real.sqrt u := by
    rw [div_mul_eq_mul_div,le_div_iff₀ he]; linarith
  linarith only [h₂,hl,mul_le_mul_of_nonneg_left h₆ hu,mul_nonneg hu hu₀,
    mul_nonneg he.le (mul_nonneg (sub_nonneg.mpr ha') hs)]

end Midpoint
