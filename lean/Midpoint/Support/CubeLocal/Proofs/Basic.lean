-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

theorem tv_nonneg (f g : Density n) : 0 ≤ tv f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem distCube_nonneg (f : Density n) : 0 ≤ distCube f :=
  le_ciInf fun _ => tv_nonneg _ _

theorem distCube_le (f : Density n) (A : Frame n) :
    distCube f ≤ tv f (unif (A '' cube n)) :=
  ciInf_le ⟨0, forall_mem_range.mpr fun _ => tv_nonneg _ _⟩ A

theorem cube_vol (n : ℕ) : vol (cube n) = 2 ^ n := by
  unfold vol cube Measure.real
  rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num

theorem cube_body (n : ℕ) : Body (cube n) := by
  refine ⟨isCompact_Icc, convex_Icc _ _, ?_, ?_⟩
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    change Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => (1 : ℝ)) ∈ 𝓝 (0 : Space n)
    refine mem_of_superset (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num)) ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hb (i : Fin n) : |x i| ≤ 1 :=
      (norm_le_pi_norm x i).trans hx.le
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  · rintro x ⟨hl, hu⟩
    constructor <;> intro i
    · simpa using neg_le_neg (hu i)
    · simpa using neg_le_neg (hl i)

end CubeLocal
