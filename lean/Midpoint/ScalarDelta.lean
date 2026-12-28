-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

def remainder (x : ℝ) : ℝ := x - 1 - Real.log x

theorem sq_control {x : ℝ} (hx : 0 < x) :
    (x-1)^2 ≤ 8 * (remainder x + (remainder x)^2) := by
  have hspos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    calc
      Real.log x = Real.log ((Real.sqrt x)^2) :=
        congrArg Real.log hsq.symm
      _ = 2 * Real.log (Real.sqrt x) := by
        simp
  have hlog_bound : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos hspos
  have hrem : (Real.sqrt x - 1)^2 ≤ remainder x := by
    unfold remainder
    nlinarith only [hsq, hlog, hlog_bound]
  have hrem_nonneg : 0 ≤ remainder x :=
    le_trans (sq_nonneg _) hrem
  have hrem_sq : ((Real.sqrt x - 1)^2)^2 ≤ (remainder x)^2 := by
    have hprod := mul_nonneg
      (sub_nonneg.mpr hrem)
      (add_nonneg hrem_nonneg (sq_nonneg (Real.sqrt x - 1)))
    nlinarith only [hprod]
  have hrepr :
      x - 1 = (Real.sqrt x - 1)^2 + 2 * (Real.sqrt x - 1) := by
    nlinarith only [hsq]
  have hbasic :
      (x - 1)^2 ≤
        2 * ((Real.sqrt x - 1)^2)^2 + 8 * (Real.sqrt x - 1)^2 := by
    rw [hrepr]
    nlinarith only [sq_nonneg
      ((Real.sqrt x - 1)^2 - 2 * (Real.sqrt x - 1))]
  nlinarith only [hbasic, hrem, hrem_sq, sq_nonneg (remainder x)]

theorem remainder_quadratic {x : ℝ} (hx : 1/2 ≤ x) :
    remainder x ≤ 2 * (x-1)^2 := by
  have hxpos : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hinv : -Real.log x ≤ x⁻¹ - 1 := by
    simpa only [Real.log_inv] using
      (Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos))
  have hmul := mul_le_mul_of_nonneg_left hinv hxpos.le
  have hcancel : x * x⁻¹ = 1 := by simp [hxne]
  have hquadratic : x * remainder x ≤ (x - 1)^2 := by
    unfold remainder
    nlinarith only [hmul, hcancel]
  have hnonneg : 0 ≤ remainder x := by
    unfold remainder
    linarith only [Real.log_le_sub_one_of_pos hxpos]
  have hhalf : (1 / 2 : ℝ) * remainder x ≤ x * remainder x :=
    mul_le_mul_of_nonneg_right hx hnonneg
  nlinarith only [hquadratic, hhalf]

end Midpoint
