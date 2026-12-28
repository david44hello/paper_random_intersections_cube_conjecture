-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

/-- One third of the negative primitive of the cube weight. -/
def U (b : ℝ) : ℝ :=
  b - b^3 + (1+b)^2 * Real.log ((1+b)/2) - (1-b)^2 * Real.log ((1-b)/2)

theorem log_ratio_mul (x : ℝ) :
    x * Real.log (2/x) = x * Real.log 2 - x * Real.log x := by
  by_cases h : x = 0
  · simp [h]
  rw [Real.log_div (by norm_num) h,mul_sub]

theorem weight_continuous : Continuous W := by
  have h : Continuous (fun x : ℝ => x * Real.log (2/x)) := by
    simp_rw [log_ratio_mul]
    exact (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  exact ((continuous_const.mul ((continuous_id.pow 2).sub continuous_const)).add
    (continuous_const.mul ((h.comp (continuous_const.sub continuous_id)).add
      (h.comp (continuous_const.add continuous_id)))))

theorem U_continuous : Continuous U := by
  have h : Continuous (fun x : ℝ => x^2 * Real.log (x/2)) := by
    have he (x : ℝ) : x^2 * Real.log (x/2) = -(x * (x * Real.log 2 - x * Real.log x)) := by
      rw [← log_ratio_mul, ← inv_div (2:ℝ) x, Real.log_inv]
      ring
    simp_rw [he]
    exact (continuous_id.mul ((continuous_id.mul continuous_const).sub Real.continuous_mul_log)).neg
  exact (((continuous_id.sub (continuous_id.pow 3)).add
    (h.comp (continuous_const.add continuous_id))).sub (h.comp (continuous_const.sub continuous_id)))

theorem primitive_derivative {x : ℝ} (hx : -1 < x) (hx' : x < 1) :
    HasDerivAt (fun t => -(3 * U t)) (W x) x := by
  have hp := (hasDerivAt_id' x).const_add (1:ℝ)
  have hm := (hasDerivAt_id' x).const_sub (1:ℝ)
  have h₁ := ((hp.div_const 2).log (by dsimp; linarith : (1+x)/2 ≠ 0))
  have h₂ := ((hm.div_const 2).log (by dsimp; linarith : (1-x)/2 ≠ 0))
  have h := (((((hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 3)).add
    ((hp.pow 2).mul h₁)).sub ((hm.pow 2).mul h₂)).const_mul 3).neg
  convert h using 1
  · rfl
  simp only [W, Pi.pow_apply]
  have hlog (z : ℝ) : Real.log (2/z) = -Real.log (z/2) := by rw [← Real.log_inv, inv_div]
  rw [hlog,hlog]
  have hpx : 1+x ≠ 0 := by linarith
  have hmx : 1-x ≠ 0 := by linarith
  field_simp
  ring

theorem primitive_eval {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    -(∫ x in (0 : ℝ)..b, W x) = 3 * U b := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
    (continuous_const.mul U_continuous).neg.continuousOn
    (fun x hx => primitive_derivative (by linarith [hx.1]) (hx.2.trans_le hb'))
    (weight_continuous.intervalIntegrable _ _)
  rw [he]
  simp [show U 0 = 0 by simp [U]]

theorem weight_even (x : ℝ) : W (-x) = W x := by
  simp only [W,neg_sq,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem weight_mean_zero : (∫ x in (-1 : ℝ)..1, W x) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (-1:ℝ) ≤ 1 by norm_num) (continuous_const.mul U_continuous).neg.continuousOn
    (fun _ hx => primitive_derivative hx.1 hx.2)
    (weight_continuous.intervalIntegrable _ _)
  rw [h]
  norm_num [U]

end Midpoint
