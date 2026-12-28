-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ScalarTilt

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

theorem drift_log (v : ℝ) (hv : 6/10000 ≤ v) :
    let t : ℝ := (1-1/v)/10000
    t + 3*t^2 ≤ Real.log v / 10000 := by
  have hvpos : 0 < v := by linarith
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.2 hvpos
  have hsv : (Real.sqrt v)^2 = v := Real.sq_sqrt hvpos.le
  have hs50 : (1 : ℝ) / 50 ≤ Real.sqrt v := by
    by_contra h
    have hlt : Real.sqrt v < (1 : ℝ) / 50 := lt_of_not_ge h
    have hm : 0 ≤ Real.sqrt v * ((1 : ℝ) / 50 - Real.sqrt v) :=
      mul_nonneg (Real.sqrt_nonneg v) (sub_nonneg.mpr hlt.le)
    nlinarith only [hv, hsv, hlt, hm]
  let r : ℝ := (Real.sqrt v)⁻¹
  have hr0 : 0 ≤ r := le_of_lt (inv_pos.mpr hs)
  have hr50 : r ≤ 50 := by
    dsimp [r]
    rw [← one_div, div_le_iff₀ hs]
    linarith only [hs50]
  have hr2 : r^2 = 1 / v := by
    dsimp [r]
    rw [inv_pow, hsv, one_div]
  have hlogv : Real.log v = 2 * Real.log (Real.sqrt v) := by
    calc
      Real.log v = Real.log ((Real.sqrt v)^2) :=
        congrArg Real.log hsv.symm
      _ = 2 * Real.log (Real.sqrt v) := by
        rw [Real.log_pow]
        norm_num
  have hlogLower : 2 * (1 - r) ≤ Real.log v := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at h
    dsimp [r]
    linarith only [h, hlogv]
  have hbound : 0 ≤ (50 - r) * (50 + r) :=
    mul_nonneg (sub_nonneg.mpr hr50) (by linarith only [hr0])
  have hcoeff : 0 ≤ (10000 : ℝ) - 3 * (1 + r)^2 := by
    nlinarith only [hr50, hbound]
  have hgap : 0 ≤ (10000 - 3 * (1 + r)^2) * (1 - r)^2 :=
    mul_nonneg hcoeff (sq_nonneg (1 - r))
  change (1 - 1 / v) / 10000 +
    3 * ((1 - 1 / v) / 10000)^2 ≤ Real.log v / 10000
  rw [← hr2]
  nlinarith only [hlogLower, hgap]

end Midpoint
