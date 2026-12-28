-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Basis
public import Midpoint.Rigidity
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal Pointwise

namespace Midpoint

variable {n : ℕ} {K H : Set (Space n)} {r : ℝ}

theorem finite_hausdorff (hk : Body K) (hh : Body H) : Metric.hausdorffEDist K H ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hk.interiorNonempty.mono interior_subset) (hh.interiorNonempty.mono interior_subset)
    hk.compact.isBounded hh.compact.isBounded

/-- A ball of radius greater than the Hausdorff error protects its center.
Maximization on the error ball avoids any normalization of the separating functional. -/
theorem protected_center (hk : Body K) (hh : Body H) {x : Space n}
    (hball : Metric.closedBall x r ⊆ K) (hd : Metric.hausdorffDist K H < r) : x ∈ H := by
  by_contra hx
  obtain ⟨f, c, hc, hfx⟩ := geometric_hahn_banach_closed_point hh.convex hh.compact.isClosed hx
  have hr := Metric.hausdorffDist_nonneg.trans hd.le
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall (0 : Space n) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr⟩ f.continuous.continuousOn
  have hxv : x + v ∈ K := hball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)
  obtain ⟨y, hy, hd'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hxv hd
    (finite_hausdorff hk hh)
  have hm' : f (x + v - y) ≤ f v := hm (by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact hd'.le)
  rw [map_sub, map_add] at hm'
  linarith [hc y hy]

theorem inner_ball (hk : Body K) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Space n) r ⊆ K :=
  Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp (zero_interior hk))

theorem inside_dilate (hk : Body K) (hh : Body H)
    (hball : Metric.closedBall (0 : Space n) r ⊆ K)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : Metric.hausdorffDist K H < a*r) :
    dilate (1-a) K ⊆ H := by
  rintro _ ⟨x, hx, rfl⟩
  refine protected_center hk hh ?_ hd
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  let z := a⁻¹ • (y - (1-a) • x)
  have hz : z ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha]
    exact hy
  have h := hk.convex hx hz (sub_nonneg.mpr ha') ha.le (sub_add_cancel 1 a)
  simpa [z, smul_inv_smul₀ ha.ne'] using h

theorem outside_dilate (hk : Body K) (hh : Body H)
    (hball : Metric.closedBall (0 : Space n) r ⊆ K)
    {a : ℝ} (ha : 0 < a) (hd : Metric.hausdorffDist K H < a*r) :
    H ⊆ dilate (1+a) K := by
  intro y hy
  obtain ⟨x,hx,hd'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hy hd
    (finite_hausdorff hk hh)
  let z := a⁻¹ • (y-x)
  have hz : z ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right]
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha, inv_mul_le_iff₀ ha,
      ← dist_eq_norm, dist_comm]
    exact hd'.le
  have h1 : 0 < 1+a := by positivity
  refine ⟨(1+a)⁻¹ • x + (a/(1+a)) • z, hk.convex hx hz (by positivity) (by positivity)
    (by field_simp), ?_⟩
  dsimp only
  rw [smul_add, smul_inv_smul₀ h1.ne', smul_smul, mul_div_cancel₀ a h1.ne']
  simp [z, smul_inv_smul₀ ha.ne']

theorem dilate_volume (hr : 0 ≤ r) (K : Set (Space n)) :
    vol (dilate r K) = r ^ n * vol K := by
  change vol (r • K) = _
  simp only [vol, Measure.real, Measure.addHaar_smul_of_nonneg volume hr,
    Module.finrank_fin_fun, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

theorem dilate_frame (hr : 0 < r) :
    ∃ A : Frame n, ∀ x, A x = r • x :=
  ⟨diagonal (fun _ => r) (fun _ => hr), fun _ => rfl⟩

theorem dilate_body (hk : Body K) (hr : 0 < r) : Body (dilate r K) := by
  obtain ⟨A, ha⟩ := dilate_frame (n := n) hr
  have he : dilate r K = A '' K := by rw [dilate, ← funext ha]
  rw [he]
  exact hk.frame A

theorem boxVolume_le (a : Space n) (T : Frame n)
    (h : K ⊆ (fun x => a + T x) '' cube n) :
    boxVolume K ≤ vol ((fun x => a + T x) '' cube n) := by
  refine csInf_le ⟨vol K, ?_⟩ ⟨a, T, h, rfl⟩
  rintro _ ⟨b, A, h', rfl⟩
  exact enclosing_lower b A h'

theorem boxes_nonempty (hk : Body K) :
    {v : ℝ | ∃ (a : Space n) (T : Frame n),
      let Q := (fun x => a + T x) '' cube n
      K ⊆ Q ∧ v = vol Q}.Nonempty := by
  obtain ⟨A, ha, _⟩ := normalization n K hk
  refine ⟨_, 0, A.symm, ?_, rfl⟩
  intro x hx
  exact ⟨A x, ha (mem_image_of_mem A hx), by simp⟩

theorem boxVolume_mono (hh : Body H) (hsub : K ⊆ H) :
    boxVolume K ≤ boxVolume H := by
  apply le_csInf (boxes_nonempty hh)
  rintro _ ⟨a, T, h, rfl⟩
  exact boxVolume_le a T (hsub.trans h)

theorem boxVolume_dilate_le (hk : Body K) (hr : 0 < r) :
    boxVolume (dilate r K) ≤ r^n * boxVolume K := by
  rw [← div_le_iff₀' (pow_pos hr n)]
  apply le_csInf (boxes_nonempty hk)
  rintro _ ⟨a, T, h, rfl⟩
  rw [div_le_iff₀' (pow_pos hr n), ← dilate_volume hr.le]
  obtain ⟨A, ha⟩ := dilate_frame (n := n) hr
  have he : dilate r ((fun x => a + T x) '' cube n) =
      (fun x => r • a + (T.trans A) x) '' cube n := by
    rw [dilate, image_image]
    simp [smul_add, ha]
  rw [he]
  apply boxVolume_le
  rw [← he]
  exact image_mono h

theorem boxVolume_dilate (hk : Body K) (hr : 0 < r) :
    boxVolume (dilate r K) = r^n * boxVolume K := by
  refine le_antisymm (boxVolume_dilate_le hk hr) ?_
  have h := boxVolume_dilate_le (dilate_body hk hr) (inv_pos.mpr hr)
  have he : dilate r⁻¹ (dilate r K) = K := by
    simp [dilate, inv_smul_smul₀ hr.ne']
  rw [he, inv_pow, le_inv_mul_iff₀ (pow_pos hr n)] at h
  exact h

end Midpoint
