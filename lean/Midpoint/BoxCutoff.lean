-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

/-- Cut off a smooth function bounded by one on a compact set, preserving it
locally near that set and allowing an arbitrarily small increase in the bound. -/
theorem box_cutoff {n : ℕ} {R : Set (Space n)} (hR : IsCompact R)
    {f : Space n → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hb : ∀ x ∈ R, |f x| ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ x, |g x| ≤ 1 + ε) ∧ ∀ x ∈ R, g =ᶠ[𝓝 x] f := by
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn continuousOn_id
  let r : ℝ := max C 0 + 1
  have hr : 0 < r := by positivity
  -- The spatial bump ensures compact support.
  let B : ContDiffBump (0 : Space n) :=
    { rIn := r
      rOut := r + 1
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  have hR_ball : ∀ x ∈ R, x ∈ Metric.ball (0 : Space n) B.rIn := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (hC x hx).trans_lt (lt_add_of_le_of_pos (le_max_left C 0) zero_lt_one)
  -- The scalar bump cuts off values of f outside (-1 - ε, 1 + ε).
  let A : ContDiffBump (0 : ℝ) :=
    { rIn := 1 + ε / 2
      rOut := 1 + ε
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let g : Space n → ℝ := fun x => B x * (A (f x) * f x)
  have hg_diff : ContDiff ℝ (⊤ : ℕ∞) g :=
    B.contDiff.mul ((A.contDiff.comp hf).mul hf)
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact B.hasCompactSupport fun x hx =>
      subset_tsupport B (mul_ne_zero_iff.mp hx).1
  have hmul (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : |a * b| ≤ |b| := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_left (abs_nonneg b) ha'
  refine ⟨g, hg_diff, hg_supp, ?_, ?_⟩
  · intro x
    refine (hmul (B x) (A (f x) * f x)
      (by apply B.nonneg) (by apply B.le_one)).trans ?_
    by_cases hz : A (f x) = 0
    · rw [hz, zero_mul, abs_zero]
      positivity
    have hfx : f x ∈ Function.support (A : ℝ → ℝ) := hz
    rw [A.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hfx
    exact (hmul (A (f x)) (f x)
      (by apply A.nonneg) (by apply A.le_one)).trans hfx.le
  · intro x hx
    have hfx : f x ∈ Metric.ball (0 : ℝ) A.rIn := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact (hb x hx).trans_lt (lt_add_of_pos_right _ (half_pos he))
    have hA : ∀ᶠ t in 𝓝 (f x), A t = 1 :=
      A.eventuallyEq_one_of_mem_ball hfx
    filter_upwards [B.eventuallyEq_one_of_mem_ball (hR_ball x hx),
      (hf.continuous.tendsto x).eventually hA] with y hy hAy
    simp [g, hy, hAy]

end Midpoint
