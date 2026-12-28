-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

open scoped Convolution
open ContinuousLinearMap

/-- A continuous nonnegative density admits a strictly positive smooth
majorant with arbitrarily small uniform error. -/
theorem smooth_majorant {n : ℕ} {p : Density n} (hc : Continuous p) (hn : ∀ x, 0 ≤ p x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ q : Density n, ContDiff ℝ (⊤ : ℕ∞) q ∧
      ∀ x, 0 < q x ∧ p x ≤ q x ∧ q x ≤ p x + ε := by
  -- Mollify on each closed ball using uniform continuity on a larger ball.
  have hlocal (k : ℕ) :
      ∃ g : Density n, ContDiff ℝ (⊤ : ℕ∞) g ∧
        ∀ x, ‖x‖ ≤ (k : ℝ) + 2 → |g x - p x| ≤ ε / 4 := by
    let K := Metric.closedBall (0 : Space n) ((k : ℝ) + 3)
    have hu : UniformContinuousOn p K :=
      (isCompact_closedBall (0 : Space n) ((k : ℝ) + 3)).uniformContinuousOn_of_continuous
        hc.continuousOn
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.uniformContinuousOn_iff.mp hu (ε / 4) (by positivity)
    have hr : 0 < min δ 1 := lt_min hδ zero_lt_one
    let φ : ContDiffBump (0 : Space n) :=
      ⟨min δ 1 / 2, min δ 1, half_pos hr, half_lt_self hr⟩
    let g : Density n := φ.normed volume ⋆[lsmul ℝ ℝ, volume] p
    have hli := hc.locallyIntegrable (μ := volume)
    refine ⟨g, φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hli, ?_⟩
    intro x hx
    rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hc.aestronglyMeasurable ?_
    intro y hy
    have hy' : dist y x < min δ 1 := Metric.mem_ball.mp hy
    have hxK : x ∈ K := by
      unfold K
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    have hyK : y ∈ K := by
      unfold K
      rw [Metric.mem_closedBall]
      refine (dist_triangle y x 0).trans ?_
      rw [dist_zero_right]
      linarith [hy'.trans_le (min_le_right δ 1)]
    exact (hδ' y hyK x hxK (hy'.trans_le (min_le_left δ 1))).le
  choose g hg hclose using hlocal
  -- Successive smooth cutoffs preserve the preceding approximation on
  -- the inner ball and use the new approximation outside the outer ball.
  let B (k : ℕ) : ContDiffBump (0 : Space n) :=
    ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
  let f : ℕ → Density n :=
    Nat.rec (motive := fun _ => Density n) (g 0)
      (fun k u x => B k x * u x + (1 - B k x) * g (k + 1) x)
  have hstep (k : ℕ) (x : Space n) :
      f (k + 1) x = B k x * f k x + (1 - B k x) * g (k + 1) x := rfl
  have hf (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f k) ∧
      ∀ x, ‖x‖ ≤ (k : ℝ) + 2 → |f k x - p x| ≤ ε / 4 := by
    induction k with
    | zero => exact ⟨hg 0, hclose 0⟩
    | succ k ih =>
      constructor
      · change ContDiff ℝ (⊤ : ℕ∞)
          (fun x => B k x * f k x + (1 - B k x) * g (k + 1) x)
        exact ((B k).contDiff.mul ih.1).add
          ((contDiff_const.sub (B k).contDiff).mul (hg (k + 1)))
      · intro x hx
        rw [hstep k]
        have hnew := hclose (k + 1) x hx
        by_cases hz : B k x = 0
        · rw [hz, zero_mul, zero_add, sub_zero, one_mul]
          exact hnew
        have hmem : x ∈ Function.support (B k : Space n → ℝ) := hz
        rw [(B k).support_eq, Metric.mem_ball, dist_zero_right] at hmem
        have hold := ih.2 x hmem.le
        have hb : 0 ≤ B k x := by apply (B k).nonneg
        have hb' : 0 ≤ 1 - B k x := sub_nonneg.mpr (by apply (B k).le_one)
        rw [abs_le] at hold hnew ⊢
        constructor
        · linarith only [mul_le_mul_of_nonneg_left hold.1 hb,
            mul_le_mul_of_nonneg_left hnew.1 hb']
        · linarith only [mul_le_mul_of_nonneg_left hold.2 hb,
            mul_le_mul_of_nonneg_left hnew.2 hb']
  -- On each fixed inner ball the sequence is eventually constant.
  have hstable (x : Space n) (k m : ℕ) (hkm : k ≤ m) (hx : ‖x‖ < (k : ℝ)) :
      f m x = f k x := by
    induction m, hkm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hone : B m x = 1 := by
        apply (B m).one_of_mem_closedBall
        rw [Metric.mem_closedBall, dist_zero_right]
        change ‖x‖ ≤ (m : ℝ) + 1
        have hle : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [hstep m, hone, one_mul, sub_self, zero_mul, add_zero, ih]
  choose N hN using fun x : Space n => exists_nat_gt ‖x‖
  let u : Density n := fun x => f (N x) x
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hx : x ∈ Metric.ball (0 : Space n) (N x : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hN x
    have hloc : u =ᶠ[𝓝 x] f (N x) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      change f (N y) y = f (N x) y
      rcases le_total (N x) (N y) with h | h
      · exact hstable y _ _ h hy
      · exact (hstable y _ _ h (hN y)).symm
    exact (hf (N x)).1.contDiffAt.congr_of_eventuallyEq hloc
  -- Translate the uniform approximation upward by ε / 2.
  refine ⟨fun x => u x + ε / 2, hu.add contDiff_const, ?_⟩
  intro x
  have herr : |u x - p x| ≤ ε / 4 :=
    (hf (N x)).2 x (by linarith [hN x])
  obtain ⟨hlo, hhi⟩ := abs_le.mp herr
  exact ⟨by linarith [hn x], by linarith, by linarith⟩

end Midpoint
