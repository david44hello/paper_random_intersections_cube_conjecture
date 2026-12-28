-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Primitive
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open Set Filter CubeLocal
open scoped Topology
namespace Midpoint

/-- A continuous function with nonnegative derivative in the interior
of a closed interval increases across it. -/
theorem compare_ends {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,h,_⟩ := hd x hx
      exact h.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    obtain ⟨_,h,hle⟩ := hd x hx
    rwa [h.deriv]
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

theorem log_ratio_ge {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    2*x ≤ Real.log (1+x) - Real.log (1-x) := by
  let f : ℝ → ℝ := fun t => Real.log (1+t) - Real.log (1-t) - 2*t
  have hc : ContinuousOn f (Icc 0 x) := by
    intro t ht
    have hp : 1+t ≠ 0 := by linarith [ht.1]
    have hm : 1-t ≠ 0 := by linarith [ht.2]
    unfold f
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Ioo 0 x) : ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    have hp : 0 < 1+t := by linarith [ht.1]
    have hm : 0 < 1-t := by linarith [ht.2]
    refine ⟨_, (((((hasDerivAt_id' t).const_add 1).log hp.ne').sub
      (((hasDerivAt_id' t).const_sub 1).log hm.ne')).sub ((hasDerivAt_id' t).const_mul 2)),?_⟩
    field_simp
    nlinarith [sq_nonneg t]
  have h := compare_ends hx hc hd
  simp [f] at h
  linarith

theorem weight_derivative {x : ℝ} (hm : -1 < x) (hp : x < 1) :
    HasDerivAt W (18*x - 6*(Real.log (1+x)-Real.log (1-x))) x := by
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1-x := by linarith
  have h₁ := (hasDerivAt_id' x).const_add 1
  have h₂ := (hasDerivAt_id' x).const_sub 1
  have h := ((((hasDerivAt_id' x).pow 2).sub_const 1).const_mul 9).add
    (((h₂.mul ((h₂.log hb.ne').const_sub (Real.log 2))).add
      (h₁.mul ((h₁.log ha.ne').const_sub (Real.log 2)))).const_mul 6)
  apply (show HasDerivAt _ _ x from h).congr_of_eventuallyEq ?_ |>.congr_deriv
  · dsimp
    field_simp
    ring
  · filter_upwards [Ioo_mem_nhds hm hp] with y hy
    have hpy : 1+y ≠ 0 := by linarith [hy.1]
    have hmy : 1-y ≠ 0 := by linarith [hy.2]
    simp [W,Real.log_div (by norm_num : (2:ℝ) ≠ 0) hpy,
      Real.log_div (by norm_num : (2:ℝ) ≠ 0) hmy]

theorem weight_quadratic {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    W b ≤ W 0 + 3*b^2 := by
  let f (x : ℝ) := 3*x^2 - W x
  have hc : Continuous f := (continuous_const.mul (continuous_id.pow 2)).sub weight_continuous
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) : ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    have hp := hx.2.trans_le hb'
    have hm : -1 < x := by linarith [hx.1]
    refine ⟨_, (((hasDerivAt_id' x).pow 2).const_mul 3).sub (weight_derivative hm hp),?_⟩
    norm_num
    linarith [log_ratio_ge hx.1.le hp]
  have h := compare_ends hb hc.continuousOn hd
  unfold f at h
  linarith

theorem U_lower_left {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (3 - 4 * Real.log 2)*b - b^3/3 ≤ U b := by
  let f (x : ℝ) := -(3 * U x) - W 0 * x - x^3
  have hc : Continuous (fun x => -f x) :=
    (((continuous_const.mul U_continuous).neg.sub
      (continuous_const.mul continuous_id)).sub (continuous_id.pow 3)).neg
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) :
      ∃ d, HasDerivAt (fun y => -f y) d x ∧ 0 ≤ d := by
    have hp := hx.2.trans_le hb'
    have hm : -1 < x := by linarith [hx.1]
    refine ⟨_, (((primitive_derivative hm hp).sub
      ((hasDerivAt_id' x).const_mul (W 0))).sub ((hasDerivAt_id' x).pow 3)).neg,?_⟩
    norm_num
    linarith [weight_quadratic hx.1.le hp.le]
  have h := compare_ends hb hc.continuousOn hd
  have hw : W 0 = -9 + 12 * Real.log 2 := by norm_num [W]; ring
  have hu : U 0 = 0 := by simp [U]
  unfold f at h
  rw [hw,hu] at h
  linarith

theorem log_small_quadratic {t : ℝ} (ht : 0 < t) (h : t ≤ 1) :
    t^2 - 1 ≤ 2*t*Real.log t := by
  let F (x : ℝ) := x^2 - 1 - 2*x*Real.log x
  have hc : ContinuousOn F (Icc t 1) := by
    intro x hx
    have hx' := (ht.trans_le hx.1).ne'
    unfold F
    fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioo t 1) : ∃ d, HasDerivAt F d x ∧ 0 ≤ d := by
    have hx' := ht.trans hx.1
    refine ⟨_, (((hasDerivAt_id' x).pow 2).sub_const 1).sub
      (((hasDerivAt_id' x).const_mul 2).mul ((hasDerivAt_id' x).log hx'.ne')),?_⟩
    have hx1 := Real.log_le_sub_one_of_pos hx'
    field_simp
    norm_num
    linarith
  have h' := compare_ends h hc hd
  simp [F] at h'
  linarith

theorem U_lower_right {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    u^2 * (Real.log (2/u) - 3/2 + 3*u/4) ≤ U (1-u) := by
  have h1 : 0 < (2-u)/2 := by linarith
  have h2 : (2-u)/2 ≤ 1 := by linarith
  have h := mul_le_mul_of_nonneg_left (log_small_quadratic h1 h2) (by linarith : 0 ≤ 2-u)
  unfold U
  rw [show 1+(1-u) = 2-u by ring,sub_sub_cancel, show Real.log (2/u) = - Real.log (u/2)
    by rw [← Real.log_inv, inv_div]]
  linarith

theorem L_pos {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : 1 ≤ L u := by
  rw [L, ite_eq_right hu.ne', Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  linarith [Real.log_nonpos hu.le hu']

theorem tL_le_one {u : ℝ} (hu : 0 < u) : u * L u ≤ 1 := by
  rw [L, ite_eq_right hu.ne', Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)) hu.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hu.ne'] at h
  linarith

theorem U_coercive {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    1/10 * b * (1-b)^2 * L (1-b) ≤ U b := by
  by_cases h1 : b = 1
  · subst b; norm_num [U]
  let u := 1-b
  have hu : 0 < u := sub_pos.mpr (lt_of_le_of_ne hb' h1)
  have hu' : u ≤ 1 := sub_le_self _ hb
  rcases le_total b (1/2) with h | h
  · have hu2 : u^2 * L u ≤ 1 := by
      rw [sq, mul_assoc]
      exact (mul_le_of_le_one_right hu.le (tL_le_one hu)).trans hu'
    calc
      _ ≤ 1/10 * b := by
        rw [mul_assoc (1/10 * b)]
        exact mul_le_of_le_one_right (by positivity) hu2
      _ ≤ (3 - 4 * Real.log 2)*b - b^3/3 := by
        have hsq := pow_le_pow_left₀ hb h 2
        nlinarith [mul_le_mul_of_nonneg_right hsq hb, mul_le_mul_of_nonneg_right
          Real.log_two_lt_d9.le hb]
      _ ≤ U b := U_lower_left hb hb'
  · have hl := Real.log_le_sub_one_of_pos (show 0 < 2*u by positivity)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hu.ne'] at hl
    have hlog : L u / 10 ≤ Real.log (2/u) - 3/2 + 3*u/4 := by
      rw [L, ite_eq_right hu.ne', Real.log_div (Real.exp_pos _).ne' hu.ne', Real.log_exp,
        Real.log_div (by norm_num : (2:ℝ) ≠ 0) hu.ne']
      have : u ≤ 1/2 := by unfold u; linarith
      linarith [Real.log_two_gt_d9]
    have hL := L_pos hu hu'
    calc
      _ = u^2 * (b * (L u/10)) := by unfold u; ring
      _ ≤ u^2 * (Real.log (2/u) - 3/2 + 3*u/4) :=
        mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left
          (by linarith : 0 ≤ L u/10) hb').trans hlog) (sq_nonneg _)
      _ ≤ U b := by simpa [u] using U_lower_right hu hu'

theorem primitive_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    3/10 * b * (1-b)^2 * L (1-b) ≤ -(∫ x in (0:ℝ)..b, W x) := by
  rw [primitive_eval hb hb']
  linarith [U_coercive hb hb']

end Midpoint
