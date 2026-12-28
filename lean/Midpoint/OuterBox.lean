-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Limits

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

def polarSet (K : Set (Space n)) : Set (Space n) :=
  {y | ∀ x ∈ K, |y ⬝ᵥ x| ≤ 1}

theorem polar_compact (hk : Body K) : IsCompact (polarSet K) := by
  obtain ⟨r, hr, hrK⟩ := inner_ball hk
  have he : polarSet K = ⋂ x ∈ K, {y | |y ⬝ᵥ x| ≤ (1:ℝ)} := by
    ext y
    simp [polarSet]
  have hc : IsClosed (polarSet K) := by
    rw [he]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (by unfold dotProduct; fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Space n) r⁻¹).of_isClosed_subset hc ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := hy (Pi.single i r) (hrK (by
    rw [Metric.mem_closedBall, dist_zero_right, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hr]))
  rw [dotProduct_single, abs_mul, abs_of_pos hr] at h
  rw [Real.norm_eq_abs, ← one_div, le_div_iff₀ hr]
  exact h

theorem polar_body (hk : Body K) : Body (polarSet K) := by
  refine ⟨polar_compact hk, ?_, ⟨0, ?_⟩, ?_⟩
  · intro y hy z hz a b ha hb hab x hx
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [hy x hx, hz x hx]
  · obtain ⟨R, hR⟩ := hk.compact.isBounded.exists_norm_le
    let B := max 1 R
    have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    let r := 1 / (((n:ℝ)+1)*B)
    have hr : 0 < r := by unfold r; positivity
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (Metric.ball_mem_nhds _ hr) ?_
    intro y hy x hx
    rw [Metric.mem_ball, dist_zero_right] at hy
    unfold dotProduct
    calc
      _ ≤ ∑ i : Fin n, |y i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, r * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm y i).trans hy.le)
          ((norm_le_pi_norm x i).trans ((hR x hx).trans (le_max_right _ _)))
          (abs_nonneg _) hr.le
      _ ≤ 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
        field_simp
        linarith
  · intro y hy x hx
    simpa using hy x hx

theorem translated_volume (a : Space n) (A : Frame n) :
    vol ((fun x => a + A x) '' cube n) = vol (A '' cube n) := by
  have he : (fun x => a + A x) '' cube n =
      (fun x => a + x) '' (A '' cube n) := by rw [image_image]
  rw [he]
  simp only [vol, Measure.real, image_add_left, measure_preimage_add]

theorem centered_containment (hk : Body K) {a : Space n} {A : Frame n}
    (h : K ⊆ (fun x => a + A x) '' cube n) : A.symm '' K ⊆ cube n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, he⟩ := h hx
  obtain ⟨v, hv, he'⟩ := h (hk.symm _ hx)
  change a + A u = x at he
  change a + A v = -x at he'
  have h₁ := congrArg A.symm he
  have h₂ := congrArg A.symm he'
  rw [map_add, A.symm_apply_apply] at h₁
  rw [map_add, A.symm_apply_apply, map_neg] at h₂
  apply cube_mem.mpr
  intro i
  have h₃ := congrFun h₁ i
  have h₄ := congrFun h₂ i
  simp only [Pi.add_apply, Pi.neg_apply] at h₃ h₄
  exact abs_le.mpr ⟨by linarith [hu.1 i, hv.2 i], by linarith [hu.2 i, hv.1 i]⟩

theorem matrix_polar (A : Frame n) (h : A '' K ⊆ cube n) :
    (LinearMap.toMatrix' A.toLinearMap)ᵀ ∈ colSet (polarSet K) := by
  intro i x hx
  change |(LinearMap.toMatrix' A.toLinearMap *ᵥ x) i| ≤ 1
  rw [LinearMap.toMatrix'_mulVec]
  exact cube_mem.mp (h (mem_image_of_mem A hx)) i

theorem maximal_frame (hk : Body K) :
    ∃ T : Frame n, T '' K ⊆ cube n ∧
      ∀ A : Frame n, A '' K ⊆ cube n →
        |LinearMap.det A.toLinearMap| ≤ |LinearMap.det T.toLinearMap| := by
  obtain ⟨M, hm, hd, hmax⟩ := max_columns (polar_body hk)
  have hd' : IsUnit Mᵀ.det := by rwa [det_transpose]
  let T := matrixFrame Mᵀ hd'
  refine ⟨T, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact cube_mem.mpr (fun i => hm i x hx)
  · intro A hA
    have h := hmax _ (matrix_polar A hA)
    rw [det_transpose, LinearMap.det_toMatrix'] at h
    change _ ≤ |LinearMap.det Mᵀ.mulVecLin|
    rwa [Matrix.det_mulVecLin, det_transpose]

theorem frame_cube_volume (A : Frame n) :
    |LinearMap.det A.toLinearMap| * vol (A.symm '' cube n) = vol (cube n) := by
  rw [← RadialGap.vol_image, image_image]
  simp

theorem boxVolume_attained (hk : Body K) :
    ∃ T : Frame n, K ⊆ T '' cube n ∧ boxVolume K = vol (T '' cube n) := by
  obtain ⟨T, ht, hm⟩ := maximal_frame hk
  have hk' : K ⊆ T.symm '' cube n := fun x hx =>
    ⟨T x, ht (mem_image_of_mem T hx), T.symm_apply_apply x⟩
  refine ⟨T.symm, hk', le_antisymm ?_ ?_⟩
  · simpa using boxVolume_le (K := K) 0 T.symm (by simpa using hk')
  · apply le_csInf (boxes_nonempty hk)
    rintro _ ⟨a, A, h, rfl⟩
    rw [translated_volume]
    have hd : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr (by
      rw [← LinearEquiv.coe_det]
      exact T.det.ne_zero)
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [frame_cube_volume]
    have he := frame_cube_volume A.symm
    rw [LinearEquiv.symm_symm] at he
    rw [← he]
    exact mul_le_mul_of_nonneg_right (hm A.symm (centered_containment hk h)) measureReal_nonneg

theorem zero_loss_box (hk : Body K) (hz : relativeLoss K = 0) : parallelotope K := by
  obtain ⟨T, ht, he⟩ := boxVolume_attained hk
  refine ⟨T, body_eq_of_null_symmdiff hk ((cube_body n).frame T) ?_⟩
  have hv : vol K = boxVolume K := by
    have h : vol K / boxVolume K = 1 := by unfold relativeLoss at hz; linarith
    exact (div_eq_one_iff_eq (hk.vol_pos.trans_le (boxVolume_bounds hk)).ne').mp h
  rw [sdiff_eq_empty.mpr ht, empty_union, vol, measureReal_sdiff ht hk.compact.measurableSet
    ((cube_body n).frame T).compact.measure_lt_top.ne]
  exact sub_eq_zero.mpr (hv.trans he).symm

/-- The minimizer equivalence, conditional only on the two preceding geometric results. -/
theorem rigidity_of_local_path (hl : LocalComparison) (hp : ErosionPath) : Rigidity := by
  intro n hn
  have hpos : 0 < n := by omega
  have hg := G_continuity n
  have hnorm := normalization n
  exact ⟨rigidity_forward, rigidity_reverse hn hl hp (lens_integrability hpos hnorm hg)
    (lens_continuity_of_body hg) hg (loss_continuous n) (extreme_G hpos hnorm hg).1
    (fun _ h => zero_loss_box h)⟩

end Midpoint
