-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Endpoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K H : Set (Space n)}

theorem box_sandwich (hk : parallelotope K) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (h₁ : dilate (1-a) K ⊆ H) (h₂ : H ⊆ dilate (1+a) K) :
    ∃ T : Frame n, dilate ((1+a)/(1-a))⁻¹ (cube n) ⊆ T '' H ∧ T '' H ⊆ cube n := by
  obtain ⟨B,rfl⟩ := hk
  have hp : 0 < 1+a := by positivity
  have hm := sub_pos.mpr ha'
  obtain ⟨S,hS⟩ := dilate_frame (n := n) (inv_pos.mpr hp)
  refine ⟨B.symm.trans S, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨(1-a) • B x,h₁ (mem_image_of_mem _ (mem_image_of_mem B hx)),?_⟩
    change S (B.symm ((1-a) • B x)) = ((1+a)/(1-a))⁻¹ • x
    rw [hS, map_smul, B.symm_apply_apply, smul_smul, inv_div, div_eq_mul_inv, mul_comm]
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := h₂ hx
    change S (B.symm ((1+a) • B y)) ∈ cube n
    rwa [hS, map_smul, B.symm_apply_apply, inv_smul_smul₀ hp.ne']

/-- There exists a ratio r > 1 for which the two box inclusions and G = 0
force the body to be a parallelepiped. -/
def BoxIsolation (n : ℕ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∀ H : Set (Space n), Body H → G H = 0 → ∀ T : Frame n,
    dilate r⁻¹ (cube n) ⊆ T '' H → T '' H ⊆ cube n → parallelotope H

theorem near_box_zero (hk : Body K) (h : parallelotope K) (hi : BoxIsolation n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ H : Set (Space n), Body H →
      Metric.hausdorffDist H K < ε → G H = 0 → parallelotope H := by
  obtain ⟨r,hr,hrig⟩ := hi
  let a := (r-1)/(r+1)
  have hp : 0 < r+1 := by linarith
  have ha : 0 < a := div_pos (sub_pos.mpr hr) hp
  have ha' : a < 1 := (div_lt_one hp).mpr (by linarith)
  have he : (1+a)/(1-a) = r := by
    rw [div_eq_iff (sub_pos.mpr ha').ne']
    unfold a
    field_simp
    ring
  obtain ⟨d,hd,hball⟩ := inner_ball hk
  refine ⟨a*d,mul_pos ha hd,fun H hh hdist hg => ?_⟩
  rw [Metric.hausdorffDist_comm] at hdist
  obtain ⟨T,h₁,h₂⟩ := box_sandwich h ha ha'
    (inside_dilate hk hh hball ha ha'.le hdist) (outside_dilate hk hh hball ha hdist)
  rw [he] at h₁
  exact hrig H hh hg T h₁ h₂

theorem zero_path (hi : BoxIsolation n) (P : Icc (0:ℝ) 1 → Set (Space n))
    (hb : ∀ t, Body (P t)) (hz : ∀ t, G (P t) = 0)
    (hc : ∀ t, Tendsto (fun u => Metric.hausdorffDist (P u) (P t)) (𝓝 t) (𝓝 0))
    (hp : parallelotope (P ⟨1,by simp⟩)) : ∀ t, parallelotope (P t) := by
  let S := {t | parallelotope (P t)}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨ε,hε,h⟩ := near_box_zero (hb t) ht hi
    filter_upwards [(hc t).eventually (gt_mem_nhds hε)] with u hu
    exact h _ (hb u) hu (hz u)
  have hcl : IsClosed S := by
    have he : S = {t | relativeLoss (P t) = 0} := by
      ext t
      exact ⟨relativeLoss_box, zero_loss_box (hb t)⟩
    rw [he]
    exact isClosed_eq (loss_continuous n P hb hc) continuous_const
  let := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_Icc : IsPreconnected (Icc (0:ℝ) 1))
  have hu : S = univ := (show IsClopen S from ⟨hcl,ho⟩).eq_univ ⟨_,hp⟩
  exact fun t => show t ∈ S from hu.symm ▸ mem_univ t

theorem rigidity_of_isolation (hi : ∀ n : ℕ, 2 ≤ n → BoxIsolation n) : Rigidity := by
  intro n hn
  refine ⟨rigidity_forward, ?_⟩
  intro hw K hk
  have hpos : 0 < n := by omega
  have hg := G_continuity n
  have hint := lens_integrability hpos (normalization n) hg
  have hc := lens_continuity_of_body hg
  obtain ⟨H, hH⟩ := (extreme_G hpos (normalization n) hg).1
  have hm := (min_equalities hH (hw H hH) (hint H hH.1)).1
  refine ⟨hm.ge.trans (hH.2 K hk), ?_, G_parallelotope⟩
  intro h
  have hmin : minimizer K := ⟨hk, fun J hJ => by rw [h, ← hm]; exact hH.2 J hJ⟩
  obtain ⟨P,hstart,hend,hpath,ht⟩ := erosion_path n hn K hk
  have hzero (t) : G (P t) = 0 := by
    have hmt := min_closure hw hint hc hg hmin (hpath t).1 (hpath t).2
    exact (min_equalities hmt (hw _ hmt) (hint _ hmt.1)).1
  rw [← hstart]
  exact zero_path (hi n hn) P (fun t => (hpath t).1) hzero ht hend _

end Midpoint
