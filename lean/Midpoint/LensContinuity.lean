-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Minima

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology

namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {s t x : Space n}

/-- Move the displacement by taking convex combinations with the origin
at every nearby admissible displacement. -/
theorem lens_shrink (hK : Body K) {r a : ℝ} (hr : Metric.ball s r ⊆ K)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : dist t s < a*r)
    (hx : x ∈ lens K s) : (1-a) • x ∈ lens K t := by
  let w := s + a⁻¹ • (t - s)
  have hw : w ∈ K := by
    apply hr
    rw [Metric.mem_ball, dist_eq_norm, show w - s = a⁻¹ • (t-s) by unfold w; abel,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_lt_iff₀ ha, ← dist_eq_norm]
    exact ht
  have hw' : (1-a) • s + a • w = t := by
    rw [show w = s + a⁻¹ • (t-s) from rfl, smul_add, smul_inv_smul₀ ha.ne',
      ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    abel
  constructor
  · have h := hK.convex hx.1 hw (sub_nonneg.mpr ha') ha.le (sub_add_cancel 1 a)
    rwa [smul_add, add_assoc, hw'] at h
  · have h := hK.convex hx.2 (hK.symm _ hw) (sub_nonneg.mpr ha') ha.le (sub_add_cancel 1 a)
    rwa [smul_sub, smul_neg, ← sub_eq_add_neg, sub_sub, hw'] at h

theorem hausdorff_lens_bound (hK : Body K) {r a R : ℝ}
    (hr : Metric.ball s r ⊆ K) (hr' : Metric.ball t r ⊆ K)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : dist t s < a*r)
    (hR : 0 ≤ R) (hb : ∀ x ∈ K, ‖x‖ ≤ R) :
    Metric.hausdorffDist (lens K t) (lens K s) ≤ a * R := by
  have he {u x : Space n} (hx : x ∈ lens K u) : dist x ((1-a) • x) ≤ a*R := by
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel, norm_smul,
      Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hb _ (lens_subset hK.convex _ hx)) ha.le
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg ha.le hR)
  · intro y hy
    exact ⟨_, lens_shrink hK hr' ha ha' (by rwa [dist_comm] : dist s t < a*r) hy, he hy⟩
  · intro y hy
    exact ⟨_, lens_shrink hK hr ha ha' ht hy, he hy⟩

theorem hausdorff_lens_tendsto (hK : Body K) (hs : s ∈ interior K) :
    Tendsto (fun t => Metric.hausdorffDist (lens K t) (lens K s)) (𝓝 s) (𝓝 0) := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.exists_norm_le
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  have hR' : 0 ≤ R := (norm_nonneg _).trans (hR s (interior_subset hs))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let a := min 1 (ε / (R+1))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_left _ _
  have haε : a * (R+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < R+1)).mp
    (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds s (show 0 < a*(r/2) by positivity)] with t ht
  change dist t s < a * (r/2) at ht
  have hb : Metric.ball t (r/2) ⊆ K :=
    (Metric.ball_subset_ball' (by nlinarith : r/2 + dist t s ≤ r)).trans hr'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (hausdorff_lens_bound hK ((Metric.ball_subset_ball (by linarith : r/2 ≤ r)).trans hr')
    hb ha ha' ht hR' hR).trans_lt (by linarith)

theorem lens_continuity_of_body (hg : BodyContinuity n) : LensContinuity n := by
  classical
  intro K hK s hs
  apply ContinuousAt.continuousWithinAt
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  let P := fun j => if u j ∈ interior K then lens K (u j) else lens K s
  have hbody (j : ℕ) : Body (P j) := by
    unfold P
    split
    · exact body_lens hK (by assumption)
    · exact body_lens hK hs
  have he : P =ᶠ[atTop] fun j => lens K (u j) := by
    filter_upwards [hu (isOpen_interior.mem_nhds hs)] with j hj
    exact ite_eq_left hj
  have hlim := (hausdorff_lens_tendsto hK hs).comp hu
  have hp : Tendsto (fun j => Metric.hausdorffDist (P j) (lens K s)) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [he] with j hj
    exact congrArg (fun L => Metric.hausdorffDist L (lens K s)) hj.symm
  apply (hg _ (body_lens hK hs) P hbody hp).congr'
  filter_upwards [he] with j hj
  exact congrArg G hj

end Midpoint
