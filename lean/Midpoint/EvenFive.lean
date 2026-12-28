-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

private def even_five_polynomial (m v : ℝ) : ℝ :=
  m^5 + 10*m^3*v^2/6 + 10*m^2*(7/40)*v^3 +
    5*m*(183/1000)*v^4 + (22/100)*v^5

private lemma even_five_shift_first (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (even_five_polynomial (a + b) b)^2 ≤
      ((a + b)^2 + b^2)^5 := by
  have h :
      0 ≤ ((a + b)^2 + b^2)^5 -
        (even_five_polynomial (a + b) b)^2 -
        (1 / 20 : ℝ) * (a - b)^2 * b^8 := by
    unfold even_five_polynomial
    ring_nf
    positivity
  have hs : 0 ≤ (1 / 20 : ℝ) * (a - b)^2 * b^8 := by
    positivity
  exact sub_nonneg.mp (le_trans hs (sub_nonneg.mp h))

private lemma even_five_shift_second (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (even_five_polynomial a (a + b))^2 ≤
      (a^2 + (a + b)^2)^5 := by
  have h :
      0 ≤ (a^2 + (a + b)^2)^5 -
        (even_five_polynomial a (a + b))^2 := by
    unfold even_five_polynomial
    ring_nf
    positivity
  exact sub_nonneg.mp h

private lemma even_five_squared {m v : ℝ}
    (hm : 0 ≤ m) (hv : 0 ≤ v) :
    (even_five_polynomial m v)^2 ≤ (m^2 + v^2)^5 := by
  rcases le_total v m with hvm | hmv
  · have h := even_five_shift_first (m - v) v
      (sub_nonneg.mpr hvm) hv
    simpa only [sub_add_cancel] using h
  · have h := even_five_shift_second m (v - m)
      hm (sub_nonneg.mpr hmv)
    have heq : m + (v - m) = v := by ring
    simpa only [heq] using h

theorem even_five {m v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) :
    m^5 + 10*m^3*v^2/6 + 10*m^2*(7/40)*v^3 + 5*m*(183/1000)*v^4 + (22/100)*v^5 ≤
      Real.sqrt (m^2+v^2) ^ 5 := by
  change even_five_polynomial m v ≤ Real.sqrt (m^2 + v^2)^5
  have hp : 0 ≤ even_five_polynomial m v := by
    unfold even_five_polynomial
    positivity
  have hr : 0 ≤ Real.sqrt (m^2 + v^2)^5 := by
    positivity
  have hsum : 0 ≤ m^2 + v^2 := by positivity
  have hsqrt : Real.sqrt (m^2 + v^2)^2 = m^2 + v^2 :=
    Real.sq_sqrt hsum
  have hs :
      (even_five_polynomial m v)^2 ≤
        (Real.sqrt (m^2 + v^2)^5)^2 := by
    calc
      (even_five_polynomial m v)^2 ≤ (m^2 + v^2)^5 :=
        even_five_squared hm hv
      _ = (Real.sqrt (m^2 + v^2)^2)^5 := by rw [hsqrt]
      _ = (Real.sqrt (m^2 + v^2)^5)^2 := by ring
  exact (sq_le_sq₀ hp hr).mp hs

end Midpoint
