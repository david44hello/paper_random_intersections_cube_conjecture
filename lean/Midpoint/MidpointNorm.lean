-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairAverage
public import Midpoint.PairTensor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem midpoint_of_scalar {q : ℝ} {even : Prop} (hq : 0 < q) (h : ScalarNorm q even)
    {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) (hs : even → unconditional A) :
    (∫ s, midpointAverage (A.indicator 1) s ^ 2 ∂centers n) ≤
      (Face.μ n).real A ^ (q⁻¹ * 2) := by
  have hf := unit_indicator hA
  have hg := unit_average hf
  have hb := pair_tensor hq h n _ _ hf hg (fun e => average_sign hA (hs e))
  rw [pair_mid_avg hf hg, pair_first_power hA hq, pair_mid_square hg] at hb
  let b := ∫ s, midpointAverage (A.indicator 1) s ^ 2 ∂centers n
  let a := (Face.μ n).real A ^ q⁻¹
  have hn : 0 ≤ b := integral_nonneg fun _ => sq_nonneg _
  simp_rw [← sq] at hb
  change b ≤ a * b ^ (2:ℝ)⁻¹ at hb
  rw [← one_div, ← Real.sqrt_eq_rpow] at hb
  rw [Real.rpow_mul measureReal_nonneg, Real.rpow_two]
  change b ≤ a ^ 2
  nlinarith only [hb, Real.sq_sqrt hn, sq_nonneg (a - Real.sqrt b)]

theorem midpoint_of_scalars (h : ScalarNorm (3/2) False) (he : ScalarNorm (5/4) True) :
    midpointNorm := by
  intro n _ A hA
  constructor
  · convert midpoint_of_scalar (by norm_num) h hA False.elim using 1
    norm_num
  · intro hu
    convert midpoint_of_scalar (by norm_num) he hA (fun _ => hu) using 1
    norm_num

end Midpoint
