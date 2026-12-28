-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Scalar

@[expose] public section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open scoped Interval NNReal

/-- The distributional derivative of a monotone slope is positive on a
nonnegative absolutely continuous test function vanishing at the endpoints.
Subtract the initial slope and use the second mean value theorem. -/
theorem monotone_test {u q : ℝ → ℝ} (hu : MonotoneOn u (Icc (-1) 1))
    (hq : AbsolutelyContinuousOnInterval q (-1) 1)
    (hl : q (-1) = 0) (hr : q 1 = 0) (hpos : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ q x) :
    IntervalIntegrable (fun x => u x * deriv q x) volume (-1) 1 ∧
    (∫ x in (-1:ℝ)..1, u x * deriv q x) ≤ 0 := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hi := hq.intervalIntegrable_deriv
  have hmul : IntervalIntegrable (fun x => u x * deriv q x) volume (-1) 1 :=
    intervalIntegrable_iff.2 <| hi.def'.smul_of_top_right <|
      (hu.memLp_isCompact isCompact_Icc).mono_measure <|
        Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)
  refine ⟨hmul, ?_⟩
  obtain ⟨ξ,hξ,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    (f := fun x => u x - u (-1)) hab (sub_nonneg.mpr le_rfl)
    (fun x hx y hy hxy => sub_le_sub (hu hx hy hxy) le_rfl) hi
  have hrest : AbsolutelyContinuousOnInterval q ξ 1 :=
    hq.mono (by rw [uIcc_of_le hξ.2, uIcc_of_le hab]; exact Icc_subset_Icc_left hξ.1)
  simp_rw [sub_mul] at he
  rw [intervalIntegral.integral_sub hmul (hi.const_mul _), intervalIntegral.integral_const_mul,
    hq.integral_deriv_eq_sub, hrest.integral_deriv_eq_sub, hl, hr] at he
  have hu' := hu (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  nlinarith [mul_nonneg (sub_nonneg.mpr hu') (hpos ξ hξ)]

variable {n : ℕ} {δ : ℝ}

private theorem ac_comp {g f : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Icc (-δ) δ))
    (hf : AbsolutelyContinuousOnInterval f (-1) 1)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |f x| ≤ δ) :
    AbsolutelyContinuousOnInterval (fun x => g (f x)) (-1) 1 := by
  obtain ⟨k,hk⟩ := hg.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hk.comp_absolutelyContinuousOnInterval
    (by rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact fun x hx => abs_le.mp (hb x hx)) hf

/-- One-dimensional weighted integration by parts with no smoothness
assumption on the convex function. Here p is the derivative of W². -/
theorem line_comparison (h : Small n δ) {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hac : AbsolutelyContinuousOnInterval f (-1) 1)
    (hb : ∀ x ∈ Icc (-1:ℝ) 1, |f x| ≤ δ) :
    0 ≤ ∫ x in (-1:ℝ)..1,
      4 * (3*x^2-1) * (H (n+2) (f x) - (1-(n+3:ℝ)*δ)*f x) +
        (2*((n:ℝ)+3)) * ((1-x^2)*deriv f x)^2 := by
  let b := 1-((n:ℝ)+3)*δ
  let U := fun y => H (n+2) y - b*y
  let V := fun y => P (n+3) y - b
  let p := fun x : ℝ => -4*x*(1-x^2)
  let F := fun x => p x * U (f x)
  let q := fun x => (1-x^2)^2 * V (f x)
  let u := fun x => derivWithin f (Ioi x) x
  have hbase (j : ℕ) (y : ℝ) (hy : y ∈ Icc (-δ) δ) : (1+y)^j ≠ 0 :=
    (pow_pos (h.base_pos (abs_le.mpr hy)) _).ne'
  have hU : ContDiffOn ℝ 1 U (Icc (-δ) δ) := by
    unfold U H
    fun_prop (disch := exact hbase _)
  have hV : ContDiffOn ℝ 1 V (Icc (-δ) δ) := by
    unfold V P
    fun_prop (disch := exact hbase _)
  have hF : AbsolutelyContinuousOnInterval F (-1) 1 :=
    (ContDiffOn.absolutelyContinuousOnInterval
      (show ContDiffOn ℝ 1 p (uIcc (-1) 1) by unfold p; fun_prop)).fun_mul (ac_comp hU hac hb)
  have hq : AbsolutelyContinuousOnInterval q (-1) 1 :=
    (ContDiffOn.absolutelyContinuousOnInterval
      (show ContDiffOn ℝ 1 (fun x : ℝ => (1-x^2)^2) (uIcc (-1) 1) by fun_prop)).fun_mul
      (ac_comp hV hac hb)
  have hu : MonotoneOn u (Icc (-1) 1) :=
    hf.monotoneOn_rightDeriv.mono (by simp)
  have hpos (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ q x := by
    refine mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)
    simpa [b] using (h.power_bounds (by omega : n+3 ≤ n+4) (hb x hx)).1
  obtain ⟨hi,ht⟩ := monotone_test hu hq (by norm_num [q]) (by norm_num [q]) hpos
  have hlow : 0 ≤ ∫ x in (-1:ℝ)..1, deriv F x - u x * deriv q x := by
    rw [intervalIntegral.integral_sub hF.intervalIntegrable_deriv hi, hF.integral_deriv_eq_sub]
    simpa [F,p] using ht
  generalize hG : (fun x => 4 * (3*x^2-1) * (H (n+2) (f x) - (1-(n+3:ℝ)*δ)*f x) +
        (2*((n:ℝ)+3)) * ((1-x^2)*deriv f x)^2) = G
  by_cases hGi : IntervalIntegrable G volume (-1) 1
  · refine hlow.trans ?_
    apply intervalIntegral.integral_mono_ae_restrict (by norm_num)
      (hF.intervalIntegrable_deriv.sub hi) hGi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc,
      ae_restrict_of_ae hac.ae_differentiableAt] with x hx hd
    have hf' := hd (by rwa [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)])
    have hu' : u x = deriv f x := hf'.derivWithin (uniqueDiffWithinAt_Ioi _)
    have hy := h.base_pos (hb x hx)
    have dU : HasDerivAt U (V (f x)) (f x) := by
      simpa [V, U] using! (hasDerivAt_H (by omega : 0 < n+2) hy).sub
        ((hasDerivAt_id' (f x)).const_mul b)
    have dV : HasDerivAt V (-((n:ℝ)+3)*P (n+4) (f x)) (f x) := by
      simpa [V] using (hasDerivAt_P (by omega : 0 < n+3) hy).sub_const b
    have dp : HasDerivAt p (4*(3*x^2-1)) x := by
      convert ((hasDerivAt_id' x).const_mul (-4)).mul
        (((hasDerivAt_id' x).pow 2).const_sub 1) using 1
      norm_num
      ring
    have dw : HasDerivAt (fun t : ℝ => (1-t^2)^2) (p x) x := by
      convert (((hasDerivAt_id' x).pow 2).const_sub 1).pow 2 using 1
      norm_num [p]
      ring
    have dF := dp.mul ((dU.comp x hf'.hasDerivAt))
    have dq := dw.mul ((dV.comp x hf'.hasDerivAt))
    change deriv F x - u x * deriv q x ≤ G x
    rw [← hG, hu', show deriv F x = _ from dF.deriv, show deriv q x = _ from dq.deriv]
    have hp : 0 ≤ 2 - P (n+4) (f x) := by
      linarith [(h.power_bounds le_rfl (hb x hx)).2]
    have hm := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+3 by positivity) hp)
      (sq_nonneg ((1-x^2)*deriv f x))
    simp only [Function.comp_apply, U, b]
    linarith only [hm]
  · rw [intervalIntegral.integral_undef hGi]

end RadialGap
end CubeLocal
