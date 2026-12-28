-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Diagonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

theorem U_nonneg {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) : 0 ≤ U b := by
  rcases hb'.lt_or_eq with h | rfl
  · have hL := L_pos (sub_pos.mpr h) (sub_le_self 1 hb)
    exact le_trans (by have := zero_lt_one.trans_le hL; positivity) (U_coercive hb hb')
  · norm_num [U]

theorem U_small {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 3/10) :
    b^2/(1+b)^2 ≤ U b := by
  have hq := pow_le_pow_left₀ hb hb' 2
  have hlog : (22/100:ℝ) ≤ 3-4*Real.log 2 := by linarith [Real.log_two_lt_d9]
  calc
    _ ≤ 19/100*b := by
      rw [div_le_iff₀ (by positivity)]
      have h : b ≤ 19/100*(1+b)^2 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ 3/10 - b) (by linarith : 0 ≤ 1 - b)]
      linarith [mul_le_mul_of_nonneg_right h hb]
    _ ≤ (3-4*Real.log 2)*b - b^3/3 := by
      linarith [mul_le_mul_of_nonneg_right hq hb, mul_le_mul_of_nonneg_right hlog hb]
    _ ≤ U b := U_lower_left hb (by linarith)

def Uminor (t : ℝ) : ℝ := t^2 * (Real.log (2/t) - 3/2 + 3*t/4)

theorem log_five_lower : (158:ℝ)/100 ≤ Real.log 5 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/5 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  push_cast at h
  linarith [Real.log_two_gt_d9]

theorem Uminor_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt Uminor (x*(2*Real.log (2/x)-4+9*x/4)) x := by
  have hi := hasDerivAt_id' x
  have hl := ((hasDerivAt_const x (2:ℝ)).div hi hx.ne').log (by positivity : (2:ℝ)/x ≠ 0)
  apply ((hi.pow 2).mul ((hl.sub_const (3/2)).add
    ((hi.const_mul 3).div_const 4))).congr_deriv
  simp only [Pi.add_apply, Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

theorem Uminor_lower {t : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 2/5) :
    19/400 ≤ Uminor t := by
  have h0 : (19:ℝ)/400 ≤ Uminor (1/4) := by
    unfold Uminor
    rw [show (2:ℝ)/(1/4) = 2^3 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  refine h0.trans (compare_ends ht ?_ ?_)
  · exact fun x hx => (Uminor_deriv (by linarith [hx.1] : 0 < x)).continuousAt.continuousWithinAt
  intro x hx
  have hp : 0 < x := by linarith [hx.1]
  refine ⟨_,Uminor_deriv hp,mul_nonneg hp.le ?_⟩
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / (2/x) by positivity)
  rw [Real.log_div (by norm_num) (by positivity),show 5 / (2/x) = 5*x/2 by field_simp] at hl
  linarith [log_five_lower,hx.2]

theorem U_medium {b : ℝ} (hb : 3/10 ≤ b) (hb' : b ≤ 3/4) :
    19/400 ≤ U b := by
  rcases le_total b (3/5) with h | h
  · refine le_trans ?_ (U_lower_left (by linarith : 0 ≤ b) (by linarith))
    have hp : 0 < b := by linarith
    have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h))
      (by linarith : 0 ≤ b + 9/10)
    have hlog : (22/100:ℝ) ≤ 3-4*Real.log 2 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_right hlog hp.le]
  · have hu := U_lower_right (by linarith : 0 < 1-b) (by linarith)
    rw [sub_sub_cancel] at hu
    exact (Uminor_lower (by linarith : 1/4 ≤ 1-b) (by linarith)).trans hu

theorem two_medium {b c : ℝ} (hb : 3/10 ≤ b) (hb' : b ≤ 3/4) (hbc : b ≤ c)
    (hc : c ≤ 1) : intervalVariance b c ≤ U b + U c := by
  have hp : 0 ≤ b := by linarith
  exact (diagonal_dominates hp hbc hc).trans ((diagonal_bound (by linarith)
    (by linarith)).trans ((U_medium hb hb').trans (le_add_of_nonneg_right
      (U_nonneg (hp.trans hbc) hc))))

end Midpoint
