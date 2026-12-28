-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.EntropyTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def tiltExp (b v x : ℝ) := (3*x^2 - 3*(x-b)^2/v - Real.log v)/10000

theorem tilt_cont (b v : ℝ) : Continuous (fun x => Real.exp (tiltExp b v x)) := by
  unfold tiltExp
  fun_prop

theorem medium_bound (b v : ℝ) (hv : 1/1000000 ≤ v) (hv' : v ≤ 6/10000) :
    (∫ x in Icc (-1:ℝ) 1, Real.exp (tiltExp b v x)) ≤ 2 := by
  have hp : 0 < v := by linarith
  have hlog : -54 ≤ Real.log v := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hv)
    rw [show (1000000:ℝ) = 10^6 by norm_num,one_div,Real.log_inv,Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  let S := Icc (b-1/2) (b+1/2)
  have hm : MeasurableSet S := measurableSet_Icc
  have he (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      Real.exp (tiltExp b v x) ≤ 9/10 + S.indicator (fun _ => 3/25) x := by
    have hx' : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      have hd := div_nonneg (show 0 ≤ 3*(x-b)^2 by positivity) hp.le
      have hu : tiltExp b v x ≤ 1/100 := by unfold tiltExp; linarith
      refine (Real.exp_le_exp.mpr hu).trans ?_
      exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
    · rw [indicator_of_notMem h,add_zero]
      have h₁ : 1/2 ≤ |x-b| := le_of_not_gt fun h₀ =>
        h (by obtain ⟨h₁,h₂⟩ := abs_lt.mp h₀; exact ⟨by linarith,by linarith⟩)
      have h₂ : 1250 ≤ 3*(x-b)^2/v := by
        rw [le_div_iff₀ hp]
        nlinarith [sq_abs (x-b)]
      have hu : 10/9 ≤ -tiltExp b v x + 1 := by unfold tiltExp; linarith
      have hl := hu.trans (Real.add_one_le_exp (-tiltExp b v x))
      rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at hl
      linarith
  have hs : volume.real S = 1 := by
    unfold S
    rw [Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  have hi : Integrable (S.indicator (fun _ => (3:ℝ)/25)) volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hc : IntegrableOn (fun _ : ℝ => (9:ℝ)/10) (Icc (-1:ℝ) 1) := integrable_const _
  refine (setIntegral_mono_on ((tilt_cont b v).continuousOn.integrableOn_compact isCompact_Icc)
    (hc.add hi.integrableOn) measurableSet_Icc he).trans ?_
  rw [integral_add' hc hi.integrableOn,setIntegral_const,smul_eq_mul]
  have hle := setIntegral_le_integral (s := Icc (-1:ℝ) 1) hi
    (ae_of_all _ fun x => indicator_nonneg (fun _ _ => by norm_num) x)
  rw [integral_indicator_const (μ := volume) _ hm,hs,one_smul] at hle
  rw [Real.volume_real_Icc]
  norm_num
  linarith

theorem pair_tilt_bound (b v x : ℝ) (hv : 6/10000 ≤ v) (hx : |x| ≤ 1) :
    (Real.exp (tiltExp b v x) + Real.exp (tiltExp b v (-x)))/2 ≤
      Real.exp (tiltExp 0 v x) := by
  have hp : 0 < v := by linarith
  let a := tiltExp 0 v x - 3*b^2/(10000*v)
  let t := 6*b*x/(10000*v)
  have h₁ : tiltExp b v x = a+t := by unfold a t tiltExp; ring
  have h₂ : tiltExp b v (-x) = a+ -t := by unfold a t tiltExp; ring
  rw [h₁,h₂,Real.exp_add,Real.exp_add,← mul_add,mul_div_assoc,← Real.cosh_eq]
  refine (mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx' : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hh : 6*b^2*x^2 ≤ 10000*v*b^2 := by
    linarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg b),mul_le_mul_of_nonneg_right hv (sq_nonneg b)]
  unfold a t
  field_simp
  linarith

theorem scalar_tilt_centered (v : ℝ) (hv : 6/10000 ≤ v)
    (hl : (1-1/v)/10000 + 3*((1-1/v)/10000)^2 ≤ Real.log v / 10000) :
    (∫ x in Icc (-1:ℝ) 1, Real.exp (tiltExp 0 v x)) ≤ 2 := by
  let t := (1-1/v)/10000
  let u := Real.log v / 10000
  have hp : 0 < v := by linarith
  have ht : |t| ≤ 1/3 := by
    have hh := (div_le_iff₀ hp).mpr (by linarith : (1:ℝ) ≤ 2000*v)
    unfold t
    exact abs_le.mpr ⟨by linarith,by linarith [one_div_pos.mpr hp]⟩
  have h (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
      Real.exp (tiltExp 0 v x) ≤ Real.exp (-u) * (1 + (t+3*t^2)*(3*x^2)) := by
    have hx₀ : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    have hx₁ : |t*(3*x^2)| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*x^2)]
      nlinarith
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx₁)).2
    rw [show tiltExp 0 v x = -u+t*(3*x^2) by unfold t u tiltExp; ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hx₀ (sq_nonneg (t*x))]
  have hc : Continuous (fun x : ℝ => 3*x^2) := by fun_prop
  have hmean : (∫ x in Icc (-1:ℝ) 1, 3*x^2) = 2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have h₁ := hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := (-1:ℝ)) (b := 1)) (μ := volume)
  have h₂ := setIntegral_mono_on
    ((tilt_cont 0 v).continuousOn.integrableOn_compact isCompact_Icc)
    (((integrable_const (1:ℝ)).add (h₁.const_mul (t+3*t^2))).const_mul (Real.exp (-u)))
    measurableSet_Icc h
  refine h₂.trans ?_
  rw [integral_const_mul,integral_add' (integrable_const _) (h₁.const_mul _),integral_const_mul,
    hmean,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  change t+3*t^2 ≤ u at hl
  norm_num
  linarith [Real.add_one_le_exp u]

theorem large_variance (b v : ℝ) (hv : 6/10000 ≤ v)
    (hl : (1-1/v)/10000 + 3*((1-1/v)/10000)^2 ≤ Real.log v / 10000) :
    (∫ x in Icc (-1:ℝ) 1, Real.exp (tiltExp b v x)) ≤ 2 := by
  let f := fun x => Real.exp (tiltExp b v x)
  have hc : Continuous f := tilt_cont b v
  have hi : IntegrableOn f (Icc (-1:ℝ) 1) := hc.continuousOn.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun x => f (-x)) (Icc (-1:ℝ) 1) :=
    (hc.comp continuous_neg).continuousOn.integrableOn_compact isCompact_Icc
  have he : (∫ x in Icc (-1:ℝ) 1, f (-x)) = ∫ x in Icc (-1:ℝ) 1, f x := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      intervalIntegral.integral_comp_neg,neg_neg,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  have h : (∫ x in Icc (-1:ℝ) 1, (f x + f (-x))/2) ≤
      ∫ x in Icc (-1:ℝ) 1, Real.exp (tiltExp 0 v x) :=
    setIntegral_mono_on ((hi.add hj).div_const _) ((tilt_cont 0 v).continuousOn.integrableOn_compact
      isCompact_Icc) measurableSet_Icc fun x hx => pair_tilt_bound b v x hv (abs_le.mpr hx)
  rw [integral_div,integral_add hi hj,he,add_self_div_two] at h
  exact h.trans (scalar_tilt_centered v hv hl)

end Midpoint
