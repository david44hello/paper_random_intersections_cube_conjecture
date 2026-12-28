-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.OuterBox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem polar_separate (hk : Body K) {x : Space n} (hx : x ∉ K) :
    ∃ v ∈ polarSet K, 1 < v ⬝ᵥ x := by
  obtain ⟨f,c,hf,hx'⟩ := geometric_hahn_banach_closed_point hk.convex hk.compact.isClosed hx
  have hc : 0 < c := by simpa using hf 0 (interior_subset (zero_interior hk))
  let v : Space n := fun i => f (Pi.single i 1) / c
  have he (y : Space n) : v ⬝ᵥ y = f y / c := by
    have hy : (∑ i, y i • (Pi.single i (1:ℝ) : Space n)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← hy, map_sum, Finset.sum_div]
    unfold dotProduct v
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    ring
  refine ⟨v, ?_, by rw [he, one_lt_div hc]; exact hx'⟩
  intro y hy
  have hm := hf (-y) (hk.symm _ hy)
  rw [map_neg] at hm
  rw [he, abs_div, abs_of_pos hc, div_le_one hc, abs_le]
  exact ⟨by linarith, (hf y hy).le⟩

theorem maximal_contacts (hk : Body K) {A : Mat n} (ha : A ∈ colSet (polarSet K))
    (hd : IsUnit A.det) (hmax : ∀ B ∈ colSet (polarSet K), |B.det| ≤ |A.det|)
    (ht : IsUnit Aᵀ.det) : contacts (matrixFrame Aᵀ ht '' K) := by
  intro i
  by_contra hn
  obtain ⟨v,hv,hi⟩ := polar_separate (hk.frame (matrixFrame Aᵀ ht)) hn
  rw [dotProduct_single_one] at hi
  have hmem : A *ᵥ v ∈ polarSet K := by
    intro x hx
    have h := hv _ (mem_image_of_mem (matrixFrame Aᵀ ht) hx)
    change |v ⬝ᵥ Aᵀ *ᵥ x| ≤ 1 at h
    rw [dotProduct_transpose_mulVec, dotProduct_comm] at h
    exact h
  have h := hmax _ (update_col_mem ha hmem i)
  rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer A _ hd,
    mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul] at h
  have hb : |v i| ≤ 1 := (mul_le_mul_iff_right₀ (abs_pos.mpr hd.ne_zero)).mp (by simpa using h)
  exact (not_le.mpr hi) ((le_abs_self _).trans hb)

/-- The polar normalization simultaneously minimizes outer volume and attains
every axis contact. In these coordinates the two loss conventions agree. -/
theorem polar_normalization (hk : Body K) :
    ∃ T : Frame n, T '' K ⊆ cube n ∧ contacts (T '' K) ∧
      boxVolume K = vol (T.symm '' cube n) ∧ relativeLoss K = loss (T '' K) := by
  obtain ⟨A, ha, hd, hm⟩ := max_columns (polar_body hk)
  have ht : IsUnit Aᵀ.det := by rwa [det_transpose]
  let T := matrixFrame Aᵀ ht
  have hsub : T '' K ⊆ cube n := by
    rintro _ ⟨x,hx,rfl⟩
    exact cube_mem.mpr (fun i => ha i x hx)
  have htmax (B : Frame n) (hB : B '' K ⊆ cube n) :
      |LinearMap.det B.toLinearMap| ≤ |LinearMap.det T.toLinearMap| := by
    have h := hm _ (matrix_polar B hB)
    rw [det_transpose, LinearMap.det_toMatrix'] at h
    change _ ≤ |LinearMap.det Aᵀ.mulVecLin|
    rwa [Matrix.det_mulVecLin, det_transpose]
  have hpos : 0 < |LinearMap.det T.toLinearMap| := abs_pos.mpr (by
    rw [← LinearEquiv.coe_det]
    exact T.det.ne_zero)
  have he : boxVolume K = vol (T.symm '' cube n) := by
    have hin : K ⊆ T.symm '' cube n := fun x hx =>
      ⟨T x, hsub (mem_image_of_mem T hx), T.symm_apply_apply x⟩
    apply le_antisymm
    · simpa using boxVolume_le (K := K) 0 T.symm (by simpa using hin)
    obtain ⟨B, hB, hb⟩ := boxVolume_attained hk
    rw [hb]
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [frame_cube_volume]
    have he' := frame_cube_volume B.symm
    rw [LinearEquiv.symm_symm] at he'
    rw [← he']
    have hb' : B.symm '' K ⊆ cube n := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨u,hu,rfl⟩ := hB hx
      simpa using hu
    exact mul_le_mul_of_nonneg_right (htmax B.symm hb') measureReal_nonneg
  refine ⟨T, hsub, maximal_contacts hk ha hd hm ht, he, ?_⟩
  rw [relativeLoss, loss, he, RadialGap.vol_image T K, ← cube_vol, ← frame_cube_volume T,
    mul_div_mul_left _ _ hpos.ne']

end Midpoint
