-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LogPair
public import Midpoint.ShortIntervals

@[expose] public section
noncomputable section
namespace Midpoint

theorem large_remainder {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    diagonalValue (1-t) ≤ Uminor (t*(1+x)) + Uminor (t*(1-x)) := by
  have h₁ : 4/5 ≤ 2*Real.log 2 - 5*t/2 + t^2 := by
    nlinarith [Real.log_two_gt_d9, sq_nonneg (t-1/4)]
  have h₂ : -(4/5) ≤ 2*Real.log (2/t) - 6 + 9*t/2 := by
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 2^2*t)
    rw [Real.log_mul (by norm_num) ht.ne', Real.log_pow] at hl
    rw [Real.log_div (by norm_num) ht.ne']
    push_cast at hl
    linarith [Real.log_two_gt_d9]
  have hq : 0 ≤ 2*Real.log 2 - 5*t/2 + t^2 +
      x^2 * (2*Real.log (2/t)-6+9*t/2) + entropyPair x := by
    linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg x),
      pow_le_pow_left₀ hx hx' 2, entropyPair_nonneg hx hx']
  apply sub_nonneg.mp
  convert mul_nonneg (sq_nonneg t) hq using 1
  rw [scaled_minor ht,scaled_minor ht,diagonalValue,sub_sub_cancel,
    Real.log_div (by norm_num) ht.ne', entropyPair]
  ring

theorem two_large {b c : ℝ} (hb : 3/4 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) : intervalVariance b c ≤ U b + U c := by
  by_cases h : b = 1
  · have hc' : c = 1 := by linarith
    subst b; subst c
    norm_num [U,intervalVariance]
  let t := 1-(b+c)/2
  let x := ((c-b)/2)/t
  have ht : 0 < t := by unfold t; have := lt_of_le_of_ne (hbc.trans hc) h; linarith
  have ht' : t ≤ 1/4 := by unfold t; linarith
  have hx : 0 ≤ x := div_nonneg (by linarith) ht.le
  have hx' : x ≤ 1 := (div_le_one ht).mpr (by unfold t; linarith)
  have hx1 : t*x = (c-b)/2 := mul_div_cancel₀ _ ht.ne'
  have h₁ : t*(1+x) = 1-b := by rw [mul_add,hx1]; unfold t; ring
  have h₂ : t*(1-x) = 1-c := by rw [mul_sub,hx1]; unfold t; ring
  have hr := large_remainder ht ht' hx hx'
  rw [h₁,h₂,show 1-t = (b+c)/2 by unfold t; ring] at hr
  have hb' := minor_le_U (by linarith : 0 ≤ 1-b) (by linarith)
  have hc' := minor_le_U (by linarith : 0 ≤ 1-c) (by linarith)
  rw [sub_sub_cancel] at hb' hc'
  refine (diagonal_dominates (by linarith : 0 ≤ b) hbc hc).trans ?_
  rw [diagonal_value]
  exact hr.trans (add_le_add hb' hc')

/-- Two centered interval tests in one dimension, in increasing order of half-length. -/
theorem two_endpoints {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    intervalVariance b c ≤ U b + U c := by
  rcases le_total b (3/10) with h | h
  · exact two_small hb h hbc hc
  rcases le_total b (3/4) with h' | h'
  · exact two_medium h h' hbc hc
  · exact two_large h' hbc hc

end Midpoint
