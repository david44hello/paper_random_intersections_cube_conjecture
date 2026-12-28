-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.DualMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def avgInterval (x : ℝ) := Icc ((x-1)/2) ((x+1)/2)
def rowTest (x : ℝ) := (avgInterval x).indicator (fun u => (1-|u|)⁻¹)

theorem adjoint_interval (g : ℝ → ℝ) (x : ℝ) :
    adjointAvg g x = ∫ t in avgInterval x, g t := by
  rw [adjoint_window,windowAvg,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_left (fun t => g (t/2)) x,
    ← smul_eq_mul,intervalIntegral.inv_smul_integral_comp_div,
    intervalIntegral.integral_of_le (by linarith),avgInterval,
    integral_Icc_eq_integral_Ioc,sub_eq_add_neg]

theorem inv_triangle_integral {a b : ℝ} (ha : -1 < a) (ha' : a ≤ 0) (hb : 0 ≤ b) (hb' : b < 1) :
    (∫ s in Icc a b, (1-|s|)⁻¹) = -Real.log (1+a) - Real.log (1-b) := by
  let f := fun s : ℝ => (1-|s|)⁻¹
  have hf : ContinuousOn f (Icc a b) := by
    intro t ht
    have hn : 1-|t| ≠ 0 := (sub_pos.mpr (abs_lt.mpr
      ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩)).ne'
    unfold f; fun_prop
  have hi : IntervalIntegrable f volume a 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha']
    exact hf.mono (Icc_subset_Icc_right hb)
  have hj : IntervalIntegrable f volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact hf.mono (Icc_subset_Icc_left ha')
  have h₁ (t) (ht : t ∈ uIcc a 0) :
      HasDerivAt (fun s => Real.log (1+s)) (f t) t := by
    rw [uIcc_of_le ha'] at ht
    have hp : 1+t ≠ 0 := by linarith [ht.1]
    simpa [f,abs_of_nonpos ht.2] using ((hasDerivAt_id' t).const_add 1).log hp
  have h₂ (t) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun s => -Real.log (1-s)) (f t) t := by
    rw [uIcc_of_le hb] at ht
    have hp : 1-t ≠ 0 := by linarith [ht.2]
    simpa [f,abs_of_nonneg ht.1,neg_div] using! (((hasDerivAt_id' t).const_sub 1).log hp).neg
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha'.trans hb),
    ← intervalIntegral.integral_add_adjacent_intervals hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ hj]
  simp [sub_eq_add_neg]

theorem row_test_avg {x t : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (ht : |t| < 1) :
    adjointAvg (rowTest x) t =
      Real.log 4 - Real.log (1 + max x t) - Real.log (1 - min x t) := by
  have ht' := abs_lt.mp ht
  have h₁ : max x t < 1 := max_lt hx.2 ht'.2
  have h₂ : -1 < min x t := lt_min (by linarith [hx.1]) ht'.1
  have hi : avgInterval t ∩ avgInterval x = Icc ((max x t-1)/2) ((min x t+1)/2) := by
    ext s
    unfold avgInterval
    simp only [mem_inter_iff,mem_Icc]
    rcases le_total t x with h|h
    · rw [max_eq_left h,min_eq_right h]
      constructor <;> intro hh <;> constructor <;> try constructor
      all_goals linarith
    rw [max_eq_right h,min_eq_left h]
    constructor <;> intro hh <;> constructor <;> try constructor
    all_goals linarith
  have hl : -1 < (max x t-1)/2 := by linarith [le_max_left x t,hx.1]
  have hu : (min x t+1)/2 < 1 := by linarith [min_le_left x t,hx.2]
  rw [adjoint_interval,rowTest,setIntegral_indicator (show MeasurableSet (avgInterval x)
    from measurableSet_Icc),hi,inv_triangle_integral hl (by linarith) (by linarith) hu,
    show 1+(max x t-1)/2 = (1+max x t)/2 by ring,show 1-(min x t+1)/2 = (1-min x t)/2 by ring,
    Real.log_div (by linarith [le_max_left x t,hx.1]) (by norm_num),
    Real.log_div (by linarith [min_le_left x t,hx.2]) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  ring

theorem rowTest_meas (x : ℝ) : Measurable (rowTest x) :=
  (measurable_const.sub measurable_id.abs).inv.indicator measurableSet_Icc

theorem interval_abs {x s : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (hs : s ∈ avgInterval x) :
    (1-x)/2 ≤ 1-|s| := by
  have hh : |s| ≤ (x+1)/2 := abs_le.mpr ⟨by linarith [hx.1,hs.1],hs.2⟩
  linarith

theorem rowTest_bound {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (s : ℝ) :
    |rowTest x s| ≤ ((1-x)/2)⁻¹ := by
  have hp : 0 < (1-x)/2 := by linarith [hx.2]
  by_cases h : s ∈ avgInterval x
  · have ht := interval_abs hx h
    rw [rowTest,indicator_of_mem h,abs_of_pos (inv_pos.mpr (hp.trans_le ht))]
    simpa only [one_div] using one_div_le_one_div_of_le hp ht
  rw [rowTest,indicator_of_notMem h,abs_zero]
  positivity

theorem rowTest_integral {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) {g : ℝ → ℝ} (_hg : Measurable g) :
    (∫ s, g s * rowTest x s ∂triangular) = adjointAvg g x := by
  rw [triangular,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    adjoint_interval,← integral_indicator (show MeasurableSet (avgInterval x) from measurableSet_Icc)]
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : s ∈ avgInterval x
  · have hp : 0 < 1-|s| := (show 0 < (1-x)/2 by linarith [hx.2]).trans_le (interval_abs hx h)
    rw [rowTest,indicator_of_mem h,indicator_of_mem h,ENNReal.toReal_ofReal hp.le,smul_eq_mul]
    field_simp
  simp [rowTest,h]

end Midpoint
