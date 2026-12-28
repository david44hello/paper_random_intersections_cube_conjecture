-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Twentieth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def binRem (m t : ℝ) (k : ℕ) :=
  (m+t)^(k+1) - m^(k+1) - (k+1:ℝ)*m^k*t

theorem binRem_succ (m t : ℝ) (k : ℕ) :
    binRem m t (k+1) = (m+t)*binRem m t k + (k+1:ℝ)*m^k*t^2 := by
  simp only [binRem,Nat.cast_succ,pow_succ]
  ring

theorem binRem_bound {m r t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (ht : |t| ≤ r) (k : ℕ) :
    |binRem m t k| * r^2 ≤ binRem m r k * t^2 := by
  induction k with
  | zero => simp [binRem]
  | succ k ih =>
    rw [binRem_succ,binRem_succ]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (sq_nonneg r)).trans ?_
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k+1:ℝ)*m^k*t^2)]
    have h : |m+t| ≤ m+r := (abs_add_le _ _).trans (by rw [abs_of_nonneg hm]; gcongr)
    have h' := mul_le_mul h ih (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by positivity)
    linarith only [h']

theorem binomial_bound {m r t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (ht : |t| ≤ r) :
    ((m+t)^20 - m^20 - 20*m^19*t) * r^2 ≤
      ((m+r)^20 - m^20 - 20*m^19*r) * t^2 := by
  have h := (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg r)).trans
    (binRem_bound hm hr ht 19)
  norm_num [binRem] at h
  exact h

end Midpoint
