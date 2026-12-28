-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.WeightBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

/-- The integrated two-endpoint variance for 0 ≤ b ≤ c ≤ 1. -/
def intervalVariance (b c : ℝ) : ℝ :=
  let t := 1 - (b+c)/2
  let e := 1 - (c-b)/2
  b^2 - 2*b*t + 2*t^2*Real.log (e/t) - 2*b^2*Real.log e - b^2*c^2

theorem one_endpoint {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    6 * intervalVariance b 1 ≤ 3 * U b := by
  rcases hb'.lt_or_eq with h | rfl
  · have hp : 0 < (1+b)/2 := by linarith
    have hm : 0 < (1-b)/2 := by linarith
    have hlog := log_small_quadratic hp (by linarith)
    have he : 3 * U b - 6 * intervalVariance b 1 =
        3*b*((1-b)*(3+b) + 4*(1+b)*Real.log ((1+b)/2)) := by
      unfold U intervalVariance
      dsimp
      rw [show 1-(b+1)/2 = (1-b)/2 by ring, show 1-(1-b)/2 = (1+b)/2 by ring,
        Real.log_div hp.ne' hm.ne']
      ring
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (by positivity) (by linarith)
  · norm_num [intervalVariance,U]

def spread (r s : ℝ) :=
  (r-s)^2 - 2*(r-s)*(1-r) + 2*(1-r)^2*(Real.log (1-s) - Real.log (1-r)) -
    2*(r-s)^2*Real.log (1-s) - (r-s)^2*(r+s)^2

theorem spread_eq {r s : ℝ} (hr : r < 1) (hs : s < 1) :
    intervalVariance (r-s) (r+s) = spread r s := by
  unfold intervalVariance spread
  dsimp only
  rw [show (r-s+(r+s))/2 = r by ring, show (r+s-(r-s))/2 = s by ring,
    Real.log_div (sub_pos.mpr hs).ne' (sub_pos.mpr hr).ne']

theorem spread_deriv (r : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (spread r) (4*(r-s)*(Real.log (1-s)+(r+s)*s)) s := by
  have hi := hasDerivAt_id' s
  have hb := hi.const_sub r
  have hc := hi.const_add r
  have he := hi.const_sub 1
  have hl := he.log (sub_pos.mpr hs).ne'
  have h₁ := (hb.pow 2).sub ((hb.const_mul 2).mul_const (1-r))
  have h₂ := (hl.sub_const (Real.log (1-r))).const_mul (2*(1-r)^2)
  have h₃ := ((hb.pow 2).const_mul 2).mul hl
  have h₄ := (hb.pow 2).mul (hc.pow 2)
  have hd := (((h₁.add h₂).sub h₃).sub h₄)
  apply hd.congr_deriv
  have hp := sub_pos.mpr hs
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem diagonal_dominates {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    intervalVariance b c ≤ intervalVariance ((b+c)/2) ((b+c)/2) := by
  by_cases he : b = c
  · subst c; rw [show (b+b)/2 = b by ring]
  let r := (b+c)/2
  let s := (c-b)/2
  have ht := lt_of_le_of_ne hbc he
  have hr : r < 1 := by unfold r; linarith
  have hs : s < 1 := by unfold s; linarith
  have hs' : 0 ≤ s := by unfold s; linarith
  have he₁ : r-s = b := by unfold r s; ring
  have he₂ : r+s = c := by unfold r s; ring
  have hcont : ContinuousOn (fun x => -spread r x) (Icc 0 s) :=
    fun x hx => (spread_deriv r (hx.2.trans_lt hs)).neg.continuousAt.continuousWithinAt
  have h : -spread r 0 ≤ -spread r s := by
    apply compare_ends hs' hcont
    intro x hx
    have hx' := hx.2.trans hs
    refine ⟨_,(spread_deriv r hx').neg,neg_nonneg.mpr ?_⟩
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2])
    have hl := Real.log_le_sub_one_of_pos (sub_pos.mpr hx')
    have hm : r+x ≤ 1 := by linarith [hx.2]
    linarith [mul_le_mul_of_nonneg_right hm hx.1.le]
  rw [← spread_eq hr hs, ← spread_eq hr zero_lt_one, he₁, he₂, sub_zero, add_zero] at h
  exact neg_le_neg_iff.mp h

end Midpoint
