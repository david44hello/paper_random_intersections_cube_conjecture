-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

theorem mixed_three {m b c : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b) (_hc : 0 ≤ c) :
    m^3 + m*b^2/2 + 3*m*c^2/2 + (7/40)*b^3 + (121/100)*b*c^2 ≤
      Real.sqrt (m^2+b^2+c^2) ^ 3 := by
  have hsq : Real.sqrt (m^2 + b^2 + c^2) ^ 2 = m^2 + b^2 + c^2 :=
    Real.sq_sqrt (by positivity)
  have hr : 0 ≤ Real.sqrt (m^2 + b^2 + c^2) :=
    Real.sqrt_nonneg _
  have hmR : m ≤ Real.sqrt (m^2 + b^2 + c^2) := by
    by_contra h
    have hlt : Real.sqrt (m^2 + b^2 + c^2) < m := lt_of_not_ge h
    have hmul :
        0 < (m - Real.sqrt (m^2 + b^2 + c^2)) *
          (m + Real.sqrt (m^2 + b^2 + c^2)) :=
      mul_pos (sub_pos.mpr hlt) (by linarith only [hr, hlt])
    nlinarith only [hmul, hsq, sq_nonneg b, sq_nonneg c]
  let z : ℝ := Real.sqrt (m^2 + b^2 + c^2) - m
  have hz : 0 ≤ z := sub_nonneg.mpr hmR
  have hR : Real.sqrt (m^2 + b^2 + c^2) = m + z := by
    dsimp [z]
    ring
  have hc2 : c^2 = z^2 + 2*m*z - b^2 := by
    rw [hR] at hsq
    nlinarith only [hsq]
  have hquad :
      0 ≤ (3 / 2 : ℝ)*z^2 - (121 / 50 : ℝ)*b*z + b^2 := by
    nlinarith only [sq_nonneg (150*z - 121*b), sq_nonneg b]
  have hA :
      0 ≤ m * ((3 / 2 : ℝ)*z^2 - (121 / 50 : ℝ)*b*z + b^2) :=
    mul_nonneg hm hquad
  have hB :
      0 ≤ z^3 - (121 / 100 : ℝ)*b*z^2 + (207 / 200 : ℝ)*b^3 := by
    have h₁ : 0 ≤ z * (z - b)^2 :=
      mul_nonneg hz (sq_nonneg (z - b))
    have h₂ : 0 ≤ b * (z - b)^2 :=
      mul_nonneg hb (sq_nonneg (z - b))
    have h₃ : 0 ≤ b^2 * z :=
      mul_nonneg (sq_nonneg b) hz
    have h₄ : 0 ≤ b^3 := pow_nonneg hb 3
    nlinarith only [h₁, h₂, h₃, h₄]
  rw [hR, hc2]
  nlinarith only [hA, hB]

end Midpoint
