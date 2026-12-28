-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.OneEndpoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

def diagonalValue (r : ℝ) : ℝ := (1-r)^2 * (-2 * Real.log (1-r) - 3 + 4*(1-r) - (1-r)^2)

def diagonalSlope (r : ℝ) : ℝ := r + r^2 + Real.log (1-r)

theorem diagonal_value (r : ℝ) : intervalVariance r r = diagonalValue r := by
  unfold intervalVariance diagonalValue
  dsimp only
  rw [sub_self,zero_div, sub_zero, Real.log_one, one_div, Real.log_inv,
    show (r+r)/2 = r by ring]
  ring

theorem diagonal_cont : Continuous diagonalValue := by
  have h : Continuous (fun r : ℝ => (1-r) * Real.log (1-r)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have he : diagonalValue = fun r =>
      -2 * (1-r) * ((1-r) * Real.log (1-r)) + (1-r)^2 * (-3 + 4*(1-r) - (1-r)^2) := by
    funext r
    unfold diagonalValue
    ring
  rw [he]
  fun_prop

theorem diagonal_deriv {r : ℝ} (hr : r < 1) :
    HasDerivAt diagonalValue (4*(1-r)*diagonalSlope r) r := by
  have ht := (hasDerivAt_id' r).const_sub 1
  have hp := sub_pos.mpr hr
  have hl := (ht.log hp.ne').const_mul (-2)
  have h := (ht.pow 2).mul (((hl.sub_const 3).add (ht.const_mul 4)).sub (ht.pow 2))
  apply h.congr_deriv
  simp only [diagonalSlope,Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
  field_simp
  ring

theorem slope_deriv {r : ℝ} (hr : r < 1) :
    HasDerivAt diagonalSlope (r*(1-2*r)/(1-r)) r := by
  have ht := hasDerivAt_id' r
  have hp := sub_pos.mpr hr
  apply ((ht.add (ht.pow 2)).add ((ht.const_sub 1).log hp.ne')).congr_deriv
  norm_num
  field_simp
  ring

theorem slope_lower : 0 < diagonalSlope (17/25) := by
  have h1 := log_small_quadratic (show (0:ℝ) < 9/10 by norm_num) (by norm_num)
  have h2 := log_small_quadratic (show (0:ℝ) < 8/9 by norm_num) (by norm_num)
  have hlog : Real.log (1-(17:ℝ)/25) =
      2*Real.log (9/10) + 2*Real.log (8/9) - Real.log 2 := by
    rw [show 1-(17:ℝ)/25 = ((9/10)^2*(8/9)^2)/2 by norm_num,
      Real.log_div (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  unfold diagonalSlope
  rw [hlog]
  linarith [Real.log_two_lt_d9]

theorem slope_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 17/25) : 0 < diagonalSlope r := by
  rcases le_total r (1/2) with h | h
  · have hm : StrictMonoOn diagonalSlope (Icc 0 r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · exact fun x hx => (slope_deriv (by linarith [hx.2] : x < 1)).continuousAt.continuousWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(slope_deriv (by linarith [hx.2] : x < 1)).deriv]
      exact div_pos (mul_pos hx.1 (by linarith [hx.2])) (by linarith [hx.2])
    have hi := hm (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
    simpa only [show diagonalSlope 0 = 0 by norm_num [diagonalSlope]] using hi
  · have hle : -(diagonalSlope r) ≤ -diagonalSlope (17/25) := by
      apply compare_ends (f := fun t => -diagonalSlope t) hr'
      · intro x hx
        exact (slope_deriv (by linarith [hx.2] : x < 1)).neg.continuousAt.continuousWithinAt
      intro x hx
      refine ⟨_,(slope_deriv (by linarith [hx.2] : x < 1)).neg, neg_nonneg.mpr ?_⟩
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (hr.le.trans hx.1.le) (by linarith [hx.1])) (by linarith [hx.2])
    linarith [slope_lower]

theorem diagonal_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    intervalVariance r r ≤ 19/400 := by
  rw [diagonal_value]
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) diagonal_cont.continuousOn
  refine (hm (show r ∈ Icc (0:ℝ) 1 from ⟨hr,hr'⟩)).trans ?_
  rcases hx.1.eq_or_lt with hx0 | hx0
  · rw [← hx0]; norm_num [diagonalValue]
  rcases hx.2.eq_or_lt with hx1 | hx1
  · rw [hx1]; norm_num [diagonalValue]
  have hmax : IsLocalMax diagonalValue x := hm.isLocalMax (Icc_mem_nhds hx0 hx1)
  have hs : diagonalSlope x = 0 := (mul_eq_zero.mp
    (hmax.hasDerivAt_eq_zero (diagonal_deriv hx1))).resolve_left
      (mul_ne_zero (by norm_num) (sub_pos.mpr hx1).ne')
  have h : 17/25 < x := lt_of_not_ge fun h => (slope_pos hx0 h).ne' hs
  have he : diagonalValue x = (x*(1-x))^2 := by
    unfold diagonalValue
    unfold diagonalSlope at hs
    rw [show Real.log (1-x) = -(x+x^2) by linarith]
    ring
  rw [he]
  have hle : x*(1-x) ≤ (17/25)*(8/25) := by nlinarith
  exact (pow_le_pow_left₀ (mul_nonneg hx0.le (sub_nonneg.mpr hx1.le)) hle 2).trans (by norm_num)

end Midpoint
