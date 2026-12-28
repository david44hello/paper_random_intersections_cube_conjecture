-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CenterRange

@[expose] public section
noncomputable section
namespace Midpoint

/-- A direct upper bound from the logarithm formula. -/
theorem second_moment_le {b c t e : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (he : e = b+t)
    (hc : c = 2-e-t) :
    b^2 - 2*b*t + 2*t^2*Real.log (e/t) - 2*b^2*Real.log e ≤ b^2*c/e := by
  have hp : 0 < e := by linarith
  have hte : t/e ≤ 1 := (div_le_one hp).mpr (by linarith)
  have h₁ := log_small_quadratic (div_pos ht hp) hte
  rw [show Real.log (t/e) = -Real.log (e/t) by rw [← Real.log_inv,inv_div]] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  field_simp at h₁ h₂
  rw [le_div_iff₀ hp]
  have h₃ := mul_le_mul_of_nonneg_left h₁ ht.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
  subst c
  subst e
  linarith only [h₃,h₄]

theorem two_small {b c : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 3/10)
    (hbc : b ≤ c) (hc : c ≤ 1) : intervalVariance b c ≤ U b + U c := by
  let t := 1-(b+c)/2
  let e := 1-(c-b)/2
  have ht : 0 < t := by unfold t; linarith
  have he : 0 < e := by unfold e; linarith
  have hp : 0 < 1+b := by linarith
  have hu := second_moment_le (c := c) (e := e) hb ht (by unfold e t; ring)
    (by unfold e t; ring)
  have hmid : b/e ≤ 2*b/(1+b) := by
    rw [div_le_div_iff₀ he hp]
    unfold e
    nlinarith
  have hv : intervalVariance b c ≤ b^2*c/e - b^2*c^2 := sub_le_sub hu le_rfl
  have hq : b^2*c/e - b^2*c^2 ≤ (b/e)^2/4 := by
    rw [show b^2*c/e = b*c*(b/e) by ring]
    nlinarith [sq_nonneg (b/e - 2*b*c)]
  calc
    _ ≤ _ := hv.trans hq
    _ ≤ (2*b/(1+b))^2/4 := by gcongr
    _ = b^2/(1+b)^2 := by rw [div_pow]; ring
    _ ≤ U b := U_small hb hb'
    _ ≤ U b + U c := le_add_of_nonneg_right (U_nonneg (hb.trans hbc) hc)

end Midpoint
