-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DualMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def rowKernel (x t : ℝ) := Real.log 4 - Real.log (1+max x t) -
  (Real.log (1-min x t) + Real.log (1+min x t))/2

def endpointRow (t : ℝ) := -(Real.log (1-t) + Real.log (1+t))/2

def endpointBound (t : ℝ) := -Real.log (1-t)/2 + (1-t)/4 + (1-t)^2/16 + (1-t)^3/48

theorem endpoint_moment :
    Integrable (fun x => (endpointBound x - 125/192)^2) seg ∧
    (∫ x, (endpointBound x - 125/192)^2 ∂seg) ≤ (17/40)^2 := by
  let a : ℝ := -125/192
  let b : ℝ := 1/4
  let c : ℝ := 1/16
  let d : ℝ := 1/48
  have h := seg_term 0 0 (a^2)
    |>.add (seg_term 1 0 (2*a*b))
    |>.add (seg_term 2 0 (2*a*c+b^2))
    |>.add (seg_term 3 0 (2*a*d+2*b*c))
    |>.add (seg_term 4 0 (2*b*d+c^2))
    |>.add (seg_term 5 0 (2*c*d))
    |>.add (seg_term 6 0 (d^2))
    |>.add (seg_term 0 1 a)
    |>.add (seg_term 1 1 b)
    |>.add (seg_term 2 1 c)
    |>.add (seg_term 3 1 d)
    |>.add (seg_term 0 2 (1/4))
  apply h.upper
  · intro x
    dsimp [endpointBound,a,b,c,d]
    rw [sub_sub_cancel]
    ring
  · norm_num [Nat.factorial]

theorem endpoint_origin : ∃ t ∈ Ico (0:ℝ) 1, endpointBound t = 125/192 := by
  have hc : ContinuousOn endpointBound (Icc (0:ℝ) (3/4)) := by
    have h : ∀ x ∈ Icc (0:ℝ) (3/4), 1-x ≠ 0 := by
      intro x hx; linarith [hx.2]
    unfold endpointBound
    fun_prop (disch := exact h)
  have h₀ : endpointBound 0 ≤ 125/192 := by norm_num [endpointBound]
  have h₁ : 125/192 ≤ endpointBound (3/4) := by
    have he : Real.log (1-(3:ℝ)/4) = -(2*Real.log 2) := by
      rw [show 1-(3:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
      norm_num
    rw [endpointBound,he]
    linarith [Real.log_two_gt_d9]
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 3/4) hc ⟨h₀,h₁⟩
  exact ⟨x,⟨hx.1, by linarith [hx.2]⟩,he⟩

theorem kernel_range {x t : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1) :
    |rowKernel x t - 1| ≤ 2/5 := by
  let u := min x t
  let v := max x t
  have hu : 0 ≤ u := le_min hx.1 ht.1
  have hu' : u ≤ 1/2 := (min_le_left _ _).trans hx.2
  have hv : v ≤ 1 := max_le (hx.2.trans (by norm_num)) ht.2
  have hv' : u ≤ v := (min_le_left x t).trans (le_max_left _ _)
  have hp : 0 < 1-u := by linarith
  have hq : 0 < 1+u := by linarith
  have h₀ : Real.log (1-u) + Real.log (1+u) ≤ 0 := by
    rw [← Real.log_mul hp.ne' hq.ne']
    exact Real.log_nonpos (by positivity) (by nlinarith [sq_nonneg u])
  have h₁ : 0 ≤ Real.log (1-u) + 3*Real.log (1+u) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,← Real.log_pow,← Real.log_mul hp.ne' (by positivity)]
    apply Real.log_nonneg
    nlinarith only [sq_nonneg u, show 0 ≤ u*(1-2*u) by exact mul_nonneg hu (by linarith),
      show 0 ≤ u^2*(1-u) by exact mul_nonneg (sq_nonneg _) hp.le,
      show 0 ≤ u^2*(1-u^2) by exact mul_nonneg (sq_nonneg _) (by nlinarith)]
  have h₂ := Real.log_le_log hq (show 1+u ≤ 1+v by linarith)
  have h₃ := Real.log_le_log (by linarith : 0 < 1+v) (show 1+v ≤ 2 by linarith)
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  change |Real.log 4 - Real.log (1+v) - (Real.log (1-u) + Real.log (1+u))/2 - 1| ≤ _
  exact abs_le.mpr ⟨by linarith [Real.log_two_gt_d9],by linarith [Real.log_two_lt_d9]⟩

theorem endpoint_mono : MonotoneOn endpointRow (Ico (0:ℝ) 1) := by
  intro s hs t ht hst
  have hs' : 0 < 1-s := sub_pos.mpr hs.2
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have hsp : 0 < 1+s := by linarith [hs.1]
  have htp : 0 < 1+t := by linarith [ht.1]
  unfold endpointRow
  rw [← Real.log_mul hs'.ne' hsp.ne',← Real.log_mul ht'.ne' htp.ne']
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_left₀ hs.1 hst 2]))) (by norm_num)

theorem kernel_diff_right {x s t : ℝ} (hx : 1/2 ≤ x)
    (hxs : x ≤ s) (hst : s ≤ t) (ht : t < 1) :
    |rowKernel x s - rowKernel x t| ≤ endpointRow t - endpointRow s := by
  have hp : 0 < 1+s := by linarith
  have hq : 0 < 1+t := by linarith
  have h : (1+t)^3*(1-t) ≤ (1+s)^3*(1-s) := by
    obtain ⟨a,ha,rfl⟩ := le_iff_exists_nonneg_add.mp (hx.trans hxs)
    obtain ⟨b,hb,rfl⟩ := le_iff_exists_nonneg_add.mp hst
    apply sub_nonneg.mp
    ring_nf
    positivity
  have hq' : 0 < 1-t := sub_pos.mpr ht
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by linarith),Real.log_mul (by positivity)
    (by linarith), Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  unfold rowKernel endpointRow
  rw [max_eq_right hxs,max_eq_right (hxs.trans hst),min_eq_left hxs,min_eq_left (hxs.trans hst)]
  exact abs_le.mpr ⟨by linarith [Real.log_le_log hp (show 1+s ≤ 1+t by linarith)],
    by linarith⟩

theorem kernel_diff_ordered {x s t : ℝ} (hx : x ∈ Ico (1/2:ℝ) 1)
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : s ≤ t) :
    |rowKernel x s - rowKernel x t| ≤ endpointRow t - endpointRow s := by
  have he (u : ℝ) (hu : u ≤ x) :
      rowKernel x u = Real.log 4 - Real.log (1+x) + endpointRow u := by
    rw [rowKernel,max_eq_left hu,min_eq_right hu,endpointRow]
    ring
  rcases le_total t x with h|h
  · rw [he s (hst.trans h),he t h,add_sub_add_left_eq_sub,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (endpoint_mono hs ht hst))]
  rcases le_total x s with h'|h'
  · exact kernel_diff_right hx.1 h' hst ht.2
  have hm := endpoint_mono hs ⟨by linarith [hx.1],hx.2⟩ h'
  have h₁ : |rowKernel x s - rowKernel x x| = endpointRow x - endpointRow s := by
    rw [he s h',he x le_rfl,add_sub_add_left_eq_sub,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hm)]
  exact (abs_sub_le _ (rowKernel x x) _).trans
    (by linarith [kernel_diff_right hx.1 le_rfl h ht.2])

theorem kernel_diff {x s t : ℝ} (hx : x ∈ Ico (1/2:ℝ) 1)
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    |rowKernel x s - rowKernel x t| ≤ |endpointRow s - endpointRow t| := by
  rcases le_total s t with h|h
  · rw [abs_sub_comm (endpointRow s)]
    exact (kernel_diff_ordered hx hs ht h).trans (le_abs_self _)
  rw [abs_sub_comm (rowKernel x s)]
  exact (kernel_diff_ordered hx ht hs h).trans (le_abs_self _)

theorem endpoint_remainder : MonotoneOn (fun t => endpointBound t - endpointRow t)
    (Ico (0:ℝ) 1) := by
  let F := fun t : ℝ => Real.log (1+t)/2 + (1-t)/4 + (1-t)^2/16 + (1-t)^3/48
  have he (x : ℝ) : endpointBound x - endpointRow x = F x := by
    unfold F endpointBound endpointRow
    ring
  intro s hs t ht hst
  dsimp only
  rw [he,he]
  apply compare_ends hst
  · intro x hx
    have hp : 1+x ≠ 0 := by linarith [hs.1,hx.1]
    unfold F
    fun_prop
  intro x hx
  have hp : 0 < 1+x := by linarith [hs.1,hx.1]
  have hq : 0 < 1-x := by linarith [ht.2,hx.2]
  have h := (hasDerivAt_id' x).const_sub 1
  refine ⟨_, ((((((hasDerivAt_id' x).const_add 1).log hp.ne').div_const 2).add
    (h.div_const 4)).add ((h.pow 2).div_const 16)).add ((h.pow 3).div_const 48),?_⟩
  norm_num
  field_simp
  nlinarith only [show 0 ≤ (1-x)^3 by positivity]

theorem endpoint_diff {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    |endpointRow s - endpointRow t| ≤ |endpointBound s - endpointBound t| := by
  rcases le_total s t with h|h
  · have he : endpointBound s - endpointRow s ≤ endpointBound t - endpointRow t :=
      endpoint_remainder hs ht h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (endpoint_mono hs ht h))]
    linarith [neg_le_abs (endpointBound s - endpointBound t)]
  have he : endpointBound t - endpointRow t ≤ endpointBound s - endpointRow s :=
    endpoint_remainder ht hs h
  rw [abs_of_nonneg (sub_nonneg.mpr (endpoint_mono ht hs h))]
  linarith [le_abs_self (endpointBound s - endpointBound t)]

theorem row_bound {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    ∃ a : ℝ, Integrable (fun t => (rowKernel x t - a)^2) seg ∧
      (∫ t, (rowKernel x t - a)^2 ∂seg) ≤ (17/40)^2 := by
  have hm (a : ℝ) : Measurable (fun t => (rowKernel x t - a)^2) := by
    unfold rowKernel; fun_prop
  rcases le_total x (1/2) with h|h
  · have he : ∀ᵐ t ∂seg, (rowKernel x t - 1)^2 ≤ (2/5:ℝ)^2 := by
      filter_upwards [seg_ae] with t ht
      simpa using pow_le_pow_left₀ (abs_nonneg _) (kernel_range ⟨hx.1,h⟩ ht) 2
    have hi : Integrable (fun t => (rowKernel x t - 1)^2) seg := by
      apply Integrable.of_bound (hm 1).aestronglyMeasurable ((2/5:ℝ)^2)
      simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using he
    refine ⟨1,hi,(integral_mono_ae hi (integrable_const _) he).trans ?_⟩
    norm_num
  obtain ⟨t,ht,he⟩ := endpoint_origin
  have hb : ∀ᵐ s ∂seg, (rowKernel x s - rowKernel x t)^2 ≤
      (endpointBound s - 125/192)^2 := by
    filter_upwards [seg_ae_open] with s hs
    have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have h' := (kernel_diff ⟨h,hx.2⟩ hs' ht).trans (endpoint_diff hs' ht)
    rw [he] at h'
    simpa using pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hi := endpoint_moment.1.mono' (hm (rowKernel x t)).aestronglyMeasurable (by
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using hb)
  exact ⟨_,hi,(integral_mono_ae hi endpoint_moment.1 hb).trans endpoint_moment.2⟩

end Midpoint
