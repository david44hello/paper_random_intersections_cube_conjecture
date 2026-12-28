-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SignSums

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K Z B : Set (Space n)} {t u : ℝ}

def stage (K Z : Set (Space n)) (t : ℝ) : Set (Space n) :=
  {x | ∀ z ∈ Z, (1-t) • x + t • z ∈ K}

theorem stage_zero (hz : Z.Nonempty) : stage K Z 0 = K := by
  obtain ⟨z,hz⟩ := hz
  ext x
  exact ⟨fun h => by simpa using h z hz, fun h y _ => by simpa using h⟩

theorem strict_dilate (hk : Body K) (ht : t ∈ Ico (0:ℝ) 1) :
    dilate t K ⊆ interior K := by
  rintro _ ⟨x,hx,rfl⟩
  have h := hk.convex.add_smul_sub_mem_interior hx (zero_interior hk)
    (show 1-t ∈ Ioc (0:ℝ) 1 from ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩)
  rw [zero_sub, smul_neg, sub_smul, one_smul, ← sub_eq_add_neg, sub_sub_cancel] at h
  exact h

theorem stage_eq (K Z : Set (Space n)) (ht : t < 1) :
    stage K Z t = dilate (1-t)⁻¹ (erode K (dilate t Z)) := by
  have h := (sub_pos.mpr ht).ne'
  ext x
  constructor
  · intro hx
    refine ⟨(1-t) • x, ?_, inv_smul_smul₀ h _⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hx z hz
  · rintro ⟨y, hy, rfl⟩ z hz
    dsimp only
    rw [smul_inv_smul₀ h]
    exact hy _ (mem_image_of_mem _ hz)

theorem stage_descendant (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ H r, Descendant K H ∧ 0 < r ∧ stage K Z t = dilate r H := by
  exact ⟨_, _, (hz.dilated t).descendant hk
    ((image_mono hzK).trans (strict_dilate hk ht)), inv_pos.mpr (sub_pos.mpr ht.2),
    stage_eq K Z ht.2⟩

theorem stage_body (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (ht : t ∈ Ico (0:ℝ) 1) : Body (stage K Z t) := by
  obtain ⟨H,r,hH,hr,he⟩ := stage_descendant hk hz hzK ht
  rw [he]
  exact dilate_body (hH.body hk) hr

theorem stage_mono (hk : Body K) (hz : Z ⊆ K) (ht : t < 1) (htu : t ≤ u)
    (hu : u ≤ 1) : stage K Z t ⊆ stage K Z u := by
  intro x hx z h
  let a := (1-u)/(1-t)
  have hd := sub_pos.mpr ht
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) hd.le
  have ha1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ha' : a*(1-t) = 1-u := div_mul_cancel₀ _ hd.ne'
  have he := hk.convex (hx z h) (hz h) ha (sub_nonneg.mpr ha1) (by ring)
  rwa [smul_add, smul_smul, ha', smul_smul, add_assoc, ← add_smul,
    show a*t + (1-a) = u by nlinarith] at he

theorem stage_contract (hk : Body K) (hz : SignSums Z) (ht : 0 ≤ t) (htu : t ≤ u)
    (hu : u < 1) {x : Space n} (hx : x ∈ stage K Z u) :
    ((1-u)/(1-t)) • x ∈ stage K Z t := by
  intro z h
  rw [smul_smul, mul_div_cancel₀ _ (sub_pos.mpr (htu.trans_lt hu)).ne']
  by_cases h0 : u = 0
  · have he := le_antisymm (htu.trans_eq h0) ht
    rw [he, ← h0]; exact hx z h
  have hu' := lt_of_le_of_ne (ht.trans htu) (Ne.symm h0)
  have hl : (1-u) • x ∈ K := by
    have hneg := hx (-z) (hz.symmetric z h)
    have hp := hx z h
    rw [smul_neg, ← sub_eq_add_neg] at hneg
    exact lens_subset hk.convex (u • z) ⟨hp,hneg⟩
  have hle : t/u ≤ 1 := (div_le_one hu').mpr htu
  have he := hk.convex hl (hx z h) (sub_nonneg.mpr hle)
    (div_nonneg ht hu'.le) (sub_add_cancel _ _)
  rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
    div_mul_cancel₀ _ h0] at he

theorem stage_distance (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (ht : 0 ≤ t) (htu : t ≤ u) (hu : u < 1)
    {R : ℝ} (hr : 0 ≤ R) (hb : ∀ x ∈ stage K Z u, ‖x‖ ≤ R) :
    Metric.hausdorffDist (stage K Z t) (stage K Z u) ≤ (u-t)/(1-t)*R := by
  have hlt := htu.trans_lt hu
  have hr' := div_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hlt.le)
  apply Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hr' hr)
  · exact fun x hx => ⟨x, stage_mono hk hzK hlt htu hu.le hx, by
      rw [dist_self]; exact mul_nonneg hr' hr⟩
  intro x hx
  refine ⟨_, stage_contract hk hz ht htu hu hx, ?_⟩
  have hd := sub_pos.mpr hlt
  have he : 1-(1-u)/(1-t) = (u-t)/(1-t) := by field_simp; ring
  rw [dist_eq_norm, show x - ((1-u)/(1-t)) • x = (1-(1-u)/(1-t)) • x by rw [sub_smul, one_smul], he, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr']
  exact mul_le_mul_of_nonneg_left (hb x hx) hr'

end Midpoint
