-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
namespace Midpoint

/-- A sum of squares absorbs every odd coefficient in the twentieth moment.
The remaining coefficients are nonnegative. -/
theorem twentieth_power (v : ℝ) (hv : 0 ≤ v) :
    let a : ℝ := 17/40
    1 + ((1+a*v)^20 - 1 - 20*a*v)/(36*a^2) ≤ (1+v^2)^10 := by
  intro a
  rw [← le_sub_iff_add_le', div_le_iff₀ (show (0:ℝ) < 36*a^2 by unfold a; norm_num)]
  let u := 28*(v-8/5*v^2)^2 + 55*(v^2-2*v^3)^2 + 250*(v^3-v^4/2)^2 +
    50*(v^4-v^5)^2 + 10*(v^5-v^6)^2 + (v^6-v^7)^2 +
    (v^7-v^8)^2 + (v^8-v^9)^2 + (v^9-v^10)^2
  have hu : 0 ≤ u := by unfold u; positivity
  apply sub_nonneg.mp
  refine hu.trans (sub_nonneg.mp ?_)
  unfold u a
  ring_nf
  positivity

end Midpoint
