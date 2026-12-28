-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Family

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K Z B : Set (Space n)}

def family (K Z B : Set (Space n)) (t : Icc (0 : ℝ) 1) : Set (Space n) :=
  if (t : ℝ) < 1 then stage K Z t else B

def reaches (K Z B : Set (Space n)) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∃ t ∈ Ico (0:ℝ) 1, dilate (1-a) B ⊆ stage K Z t

def staysInside (K Z B : Set (Space n)) : Prop :=
  ∀ t ∈ Ico (0:ℝ) 1, stage K Z t ⊆ B

theorem stage_approx (hk : Body K) (hzK : Z ⊆ K) (hb : Body B)
    (hin : staysInside K Z B) (hout : reaches K Z B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ico (0:ℝ) 1, ∀ u ∈ Ico t 1, Metric.hausdorffDist (stage K Z u) B < ε := by
  obtain ⟨R, hR⟩ := hb.compact.isBounded.exists_norm_le
  have hr : 0 ≤ R := (norm_nonneg _).trans (hR 0 (interior_subset (zero_interior hb)))
  let a := min (1/2) (ε/(R+1))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε' : a * (R+1) ≤ ε := (le_div_iff₀ (by positivity : 0 < R+1)).mp (min_le_right _ _)
  obtain ⟨t,ht,hs⟩ := hout a ha ha'
  refine ⟨t, ht, fun u hu => ?_⟩
  have hsu := hs.trans (stage_mono hk hzK ht.2 hu.1 hu.2.le)
  have hpos := mul_nonneg ha.le hr
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist hpos ?_ ?_) (by linarith)
  · intro y hy
    exact ⟨y,hin u ⟨ht.1.trans hu.1,hu.2⟩ hy, by simpa using hpos⟩
  · intro y hy
    refine ⟨(1-a) • y, hsu (mem_image_of_mem _ hy), ?_⟩
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (hR y hy) ha.le

theorem family_continuous (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (hb : Body B) (hin : staysInside K Z B) (hout : reaches K Z B)
    (t : Icc (0:ℝ) 1) :
    Tendsto (fun u => Metric.hausdorffDist (family K Z B u) (family K Z B t)) (𝓝 t) (𝓝 0) := by
  have hcoe : Tendsto (fun u : Icc (0:ℝ) 1 => (u:ℝ)) (𝓝 t) (𝓝 (t:ℝ)) :=
    continuous_subtypeVal.continuousAt
  by_cases ht : (t:ℝ) < 1
  · obtain ⟨R, hR⟩ := hb.compact.isBounded.exists_norm_le
    have hr : 0 ≤ R := (norm_nonneg _).trans (hR 0 (interior_subset (zero_interior hb)))
    have hd : Tendsto (fun u : Icc (0:ℝ) 1 => |(u:ℝ) - t| / (1 - (t:ℝ)) * R) (𝓝 t) (𝓝 0) := by
      simpa using (((hcoe.sub_const (t:ℝ)).abs).div_const (1-(t:ℝ))).mul_const R
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    · exact Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg
    filter_upwards [hcoe.eventually (gt_mem_nhds ht)] with u hu
    have hu' : (u:ℝ) < 1 := hu
    rw [family, family, ite_eq_left hu', ite_eq_left ht]
    rcases le_total (t:ℝ) (u:ℝ) with h | h
    · rw [Metric.hausdorffDist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact stage_distance hk hz hzK t.property.1 h hu' hr
        (fun x hx => hR _ (hin _ ⟨u.property.1,hu'⟩ hx))
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      apply (stage_distance hk hz hzK u.property.1 h ht hr
        (fun x hx => hR _ (hin _ ⟨t.property.1,ht⟩ hx))).trans
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (sub_nonneg.mpr h) (sub_pos.mpr ht)
          (sub_le_sub_left h _)) hr
  · have he := le_antisymm t.property.2 (le_of_not_gt ht)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r, hr, h⟩ := stage_approx hk hzK hb hin hout hε
    filter_upwards [hcoe.eventually (lt_mem_nhds (hr.2.trans_eq he.symm))] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg,
      family, family, ite_eq_right ht]
    split
    · exact h _ ⟨le_of_lt hu, by assumption⟩
    · simpa using hε

theorem stage_closure (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : inDilateClosure K (stage K Z t) := by
  obtain ⟨H,r,hH,hr,he⟩ := stage_descendant hk hz hzK ht
  intro ε hε
  exact ⟨H,r,hH,hr,by rw [he]; simpa using hε⟩

theorem endpoint_closure (hk : Body K) (hz : SignSums Z) (hzK : Z ⊆ K)
    (hb : Body B) (hin : staysInside K Z B) (hout : reaches K Z B) :
    inDilateClosure K B := by
  intro ε hε
  obtain ⟨t,ht,h⟩ := stage_approx hk hzK hb hin hout hε
  obtain ⟨H,r,hH,hr,he⟩ := stage_descendant hk hz hzK ht
  exact ⟨H,r,hH,hr,by rw [← he, Metric.hausdorffDist_comm]; exact h t ⟨le_rfl,ht.2⟩⟩

/-- A finite selection of segments suffices if its eroded bodies stay inside
one box and eventually contain all smaller concentric dilates of that box. -/
theorem path_of_sign_sums
    (h : ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Body K →
      ∃ Z B, SignSums Z ∧ Z ⊆ K ∧ parallelotope B ∧ staysInside K Z B ∧ reaches K Z B) :
    ErosionPath := by
  intro n hn K hk
  obtain ⟨Z,B,hz,hzK,hpar,hin,hout⟩ := h n hn K hk
  have hb : Body B := by
    obtain ⟨A,rfl⟩ := hpar
    exact (cube_body n).frame A
  refine ⟨family K Z B, by simp [family,stage_zero hz.nonempty],
    by simpa [family] using hpar, ?_, family_continuous hk hz hzK hb hin hout⟩
  intro t
  unfold family
  split
  · rename_i ht
    exact ⟨stage_body hk hz hzK ⟨t.property.1,ht⟩, stage_closure hk hz hzK _ ⟨t.property.1,ht⟩⟩
  · exact ⟨hb, endpoint_closure hk hz hzK hb hin hout⟩

end Midpoint
