-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Stability

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {P : ℕ → Set (Space n)}

theorem homogeneous_limit (f : Set (Space n) → ℝ)
    (hf : ∀ A B, Body A → Body B → A ⊆ B → f A ≤ f B)
    (hs : ∀ (A : Set (Space n)) (t : ℝ), Body A → 0 < t → f (dilate t A) = t^n * f A)
    (hk : Body K) (hp : ∀ j, Body (P j))
    (hd : Tendsto (fun j => Metric.hausdorffDist (P j) K) atTop (𝓝 0)) :
    Tendsto (fun j => f (P j)) atTop (𝓝 (f K)) := by
  obtain ⟨r,hr,hrk⟩ := inner_ball hk
  let a (j : ℕ) := (Metric.hausdorffDist (P j) K + 1/((j:ℝ)+1)) / r
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (hd.add tendsto_one_div_add_atTop_nhds_zero_nat).div_const r
  have ha' (j) : Metric.hausdorffDist K (P j) < a j * r := by
    rw [Metric.hausdorffDist_comm, show a j * r =
      Metric.hausdorffDist (P j) K + 1/((j:ℝ)+1) from div_mul_cancel₀ _ hr.ne']
    exact lt_add_of_pos_right _ (by positivity)
  have ha0 (j) : 0 < a j := div_pos (add_pos_of_nonneg_of_pos Metric.hausdorffDist_nonneg
    (by positivity)) hr
  have h₁ : Tendsto (fun j => (1-a j)^n * f K) atTop (𝓝 (f K)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub ha).pow n).mul_const (f K)
  have h₂ : Tendsto (fun j => (1+a j)^n * f K) atTop (𝓝 (f K)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add ha).pow n).mul_const (f K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one)] with j hj
    have h := sub_pos.mpr hj
    rw [← hs K _ hk h]
    exact hf _ _ (dilate_body hk h) (hp j) (inside_dilate hk (hp j) hrk (ha0 j) hj.le (ha' j))
  · filter_upwards with j
    have h := add_pos zero_lt_one (ha0 j)
    rw [← hs K _ hk h]
    exact hf _ _ (hp j) (dilate_body hk h) (outside_dilate hk (hp j) hrk (ha0 j) (ha' j))

theorem vol_limit (hk : Body K) (hp : ∀ j, Body (P j))
    (hd : Tendsto (fun j => Metric.hausdorffDist (P j) K) atTop (𝓝 0)) :
    Tendsto (fun j => vol (P j)) atTop (𝓝 (vol K)) :=
  homogeneous_limit vol (fun _ _ _ hb h => measureReal_mono h hb.compact.measure_lt_top.ne)
    (fun _ _ _ h => dilate_volume h.le _) hk hp hd

theorem loss_continuous (n : ℕ) : LossContinuous n := by
  intro Q hQ ht
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  have hd : Tendsto (fun j => Metric.hausdorffDist (Q (u j)) (Q x)) atTop (𝓝 0) :=
    (ht x).comp hu
  have hv := vol_limit (P := fun j => Q (u j)) (hQ x) (fun j => hQ _) hd
  have hb := homogeneous_limit (P := fun j => Q (u j)) boxVolume
    (fun _ _ _ h => boxVolume_mono h) (fun _ _ => boxVolume_dilate)
    (hQ x) (fun _ => hQ _) hd
  exact tendsto_const_nhds.sub (hv.div hb ((hQ x).vol_pos.trans_le (boxVolume_bounds (hQ x))).ne')

theorem eventually_mem_iff (hk : Body K) (hp : ∀ j, Body (P j))
    (hd : Tendsto (fun j => Metric.hausdorffDist (P j) K) atTop (𝓝 0))
    {x : Space n} (hx : x ∉ frontier K) : ∀ᶠ j in atTop, x ∈ P j ↔ x ∈ K := by
  by_cases hx' : x ∈ K
  · have hi : x ∈ interior K := by
      by_contra hn
      exact hx ⟨subset_closure hx', hn⟩
    obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (mem_interior_iff_mem_nhds.mp hi)
    filter_upwards [hd.eventually (gt_mem_nhds hr)] with j hj
    have hd' : Metric.hausdorffDist K (P j) < r := by rw [Metric.hausdorffDist_comm]; exact hj
    exact iff_of_true (protected_center hk (hp j) h hd') hx'
  · obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hk.compact.isClosed.isOpen_compl x hx'
    filter_upwards [hd.eventually (gt_mem_nhds hr)] with j hj
    refine iff_of_false (fun hm => ?_) hx'
    obtain ⟨y,hy,hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hm hj
      (finite_hausdorff (hp j) hk)
    exact h (show y ∈ Metric.ball x r by rwa [Metric.mem_ball, dist_comm]) hy

theorem moment_limit (hk : Body K) (hp : ∀ j, Body (P j))
    (hd : Tendsto (fun j => Metric.hausdorffDist (P j) K) atTop (𝓝 0))
    (f : Space n → ℝ) (hc : Continuous f) :
    Tendsto (fun j => ∫ x in P j, f x) atTop (𝓝 (∫ x in K, f x)) := by
  obtain ⟨r,hr,hrk⟩ := inner_ball hk
  let Q := dilate 2 K
  have hQ := (dilate_body hk (by norm_num : (0:ℝ) < 2)).compact
  have hev : ∀ᶠ j in atTop, P j ⊆ Q := by
    filter_upwards [hd.eventually (gt_mem_nhds hr)] with j hj
    have hs := outside_dilate hk (hp j) hrk zero_lt_one
      (by rw [one_mul, Metric.hausdorffDist_comm]; exact hj)
    norm_num at hs
    exact hs
  simp_rw [← integral_indicator (hp _).compact.measurableSet, ← integral_indicator hk.compact.measurableSet]
  apply tendsto_integral_filter_of_dominated_convergence (Q.indicator fun x => ‖f x‖)
  · exact Eventually.of_forall fun j => (hc.measurable.indicator (hp j).compact.measurableSet).aestronglyMeasurable
  · filter_upwards [hev] with j hj
    filter_upwards with x
    by_cases h : x ∈ P j
    · simp [h, hj h]
    · rw [indicator_of_notMem h, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) x
  · exact (hc.norm.continuousOn.integrableOn_compact hQ).integrable_indicator hQ.measurableSet
  · filter_upwards [ae_iff.mpr (show volume {x | ¬x ∉ frontier K} = 0 by
      simpa using hk.convex.addHaar_frontier volume)] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_iff hk hp hd hx] with j hj
    by_cases h : x ∈ K
    · simp [h, hj.mpr h]
    · simp [h, mt hj.mp h]

theorem G_continuity (n : ℕ) : BodyContinuity n := by
  intro K hk P hp hd
  have hv := vol_limit hk hp hd
  have hcov : Tendsto (fun j => cov (unif (P j))) atTop (𝓝 (cov (unif K))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    simp_rw [RadialGap.cov_entry hk, RadialGap.cov_entry (hp _)]
    exact (moment_limit hk hp hd (fun x => x i * x k) (by fun_prop)).div hv hk.vol_pos.ne'
  have hdet := (continuous_id.matrix_det.tendsto (cov (unif K))).comp hcov
  exact (((hv.log hk.vol_pos.ne').const_mul 2).sub_const ((n:ℝ)*Real.log 12)).sub
    (hdet.log (RadialGap.cov_posDef hk).det_pos.ne')

end Midpoint
