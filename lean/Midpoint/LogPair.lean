-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CenterRange

@[expose] public section
noncomputable section
open Set
namespace Midpoint

def entropyPair (x : ℝ) :=
  3*x^2 - (1+x)^2*Real.log (1+x) - (1-x)^2*Real.log (1-x)

def entropySlope (x : ℝ) :=
  4*x - 2*((1+x)*Real.log (1+x)) + 2*((1-x)*Real.log (1-x))

theorem entropyPair_cont : Continuous entropyPair := by
  have h : Continuous (fun x : ℝ => x^2*Real.log x) := by
    simp_rw [sq,mul_assoc]
    exact continuous_id.mul Real.continuous_mul_log
  exact ((continuous_const.mul (continuous_id.pow 2)).sub
    (h.comp (continuous_const.add continuous_id))).sub (h.comp (continuous_const.sub continuous_id))

theorem entropySlope_cont : Continuous entropySlope :=
  ((continuous_const.mul continuous_id).sub
    (continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.add continuous_id)))).add
      (continuous_const.mul (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)))

theorem entropyPair_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt entropyPair (entropySlope x) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := sub_pos.mpr hx.2
  have ha := (hasDerivAt_id' x).const_add 1
  have hb := (hasDerivAt_id' x).const_sub 1
  have h := ((((hasDerivAt_id' x).pow 2).const_mul 3).sub
    ((ha.pow 2).mul (ha.log hp.ne'))).sub ((hb.pow 2).mul (hb.log hm.ne'))
  apply h.congr_deriv
  simp only [Pi.pow_apply,entropySlope]
  field_simp
  ring

theorem entropySlope_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt entropySlope (-2 * Real.log ((1+x)*(1-x))) x := by
  have hp : 0 < 1+x := by linarith [hx.1]
  have hm : 0 < 1-x := sub_pos.mpr hx.2
  have ha := (hasDerivAt_id' x).const_add 1
  have hb := (hasDerivAt_id' x).const_sub 1
  have h := (((hasDerivAt_id' x).const_mul 4).sub
    ((ha.mul (ha.log hp.ne')).const_mul 2)).add ((hb.mul (hb.log hm.ne')).const_mul 2)
  apply h.congr_deriv
  rw [Real.log_mul hp.ne' hm.ne']
  field_simp
  ring

theorem entropySlope_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ entropySlope x := by
  rw [← show entropySlope 0 = 0 by norm_num [entropySlope]]
  apply compare_ends hx entropySlope_cont.continuousOn
  intro y hy
  have h : y ∈ Ioo (0:ℝ) 1 := ⟨hy.1,hy.2.trans_le hx'⟩
  have hp : 0 ≤ (1+y)*(1-y) :=
    mul_nonneg (by linarith [h.1]) (sub_nonneg.mpr h.2.le)
  exact ⟨_,entropySlope_deriv h,mul_nonneg_of_nonpos_of_nonpos (by norm_num)
    (Real.log_nonpos hp (by nlinarith [sq_nonneg y]))⟩

theorem entropyPair_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ entropyPair x := by
  have h : entropyPair 0 ≤ entropyPair x := by
    apply compare_ends hx entropyPair_cont.continuousOn
    intro y hy
    exact ⟨_,entropyPair_deriv ⟨hy.1,hy.2.trans_le hx'⟩,
      entropySlope_nonneg hy.1.le (hy.2.le.trans hx')⟩
  simpa only [show entropyPair 0 = 0 by norm_num [entropyPair]] using h

theorem scaled_minor {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Uminor (t*y) = t^2 * (y^2*(Real.log (2/t) - Real.log y - 3/2 + 3*t*y/4)) := by
  by_cases hy : y = 0
  · simp [Uminor,hy]
  unfold Uminor
  rw [show 2/(t*y) = 2/t/y by field_simp,Real.log_div (by positivity : (2:ℝ)/t ≠ 0) hy]
  ring

theorem minor_le_U {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : Uminor u ≤ U (1-u) := by
  rcases hu.eq_or_lt with he | h
  · rw [← he]; norm_num [Uminor,U]
  exact U_lower_right h hu'

end Midpoint
