-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LineGain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.Face (Smooth grad ray e along ray_mem ray_i sub_le_int)
open scoped Topology
namespace Midpoint

variable {n : ℕ} {f : Density n} {x : Space n} {i : Fin n}

theorem distance_ray (hi : x i = 0) (t : ℝ) :
    faceDistance (ray x (e i) t) = min (faceDistance x) (1-|t|) := by
  rw [faceDistance,faceDistance,ray_norm hi]
  rcases le_total ‖x‖ |t| with h | h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h 1)]
  · rw [max_eq_left h,min_eq_left (sub_le_sub_left h 1)]

theorem cap_ray (hi : x i = 0) {t : ℝ} (ht : |t| ≤ 1) :
    capped i (ray x (e i) t) = Q (min (2*faceDistance x) (1-|t|)) := by
  rw [capped,distCoord,ray_i hi,distance_ray hi,
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),min_assoc,
    min_eq_right (by linarith : 1 - |t| ≤ 2 * (1 - |t|))]

theorem cap_slope {t : ℝ} (ht : |t| < 1) (ht' : t ≠ 0) :
    ∃ d, HasDerivAt (fun u : ℝ => Q (1-|u|)) d t ∧ t*d ≤ -|t| * D (1-|t|) := by
  let s := 1 - |t|
  have hs : 0 < s := sub_pos.mpr ht
  have hlog := Real.log_nonpos hs.le (show s ≤ 1 from sub_le_self _ (abs_nonneg _))
  have hle : D s ≤ D s - s*Real.log s :=
    by linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hlog]
  rcases lt_or_gt_of_ne ht' with h | h
  · have ht₁ : HasDerivAt (fun u : ℝ => 1-|u|) 1 t := by
      apply ((hasDerivAt_id' t).const_add 1).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with u hu
      simp [abs_of_neg hu]
    have hd := (Q_deriv hs).comp t ht₁
    refine ⟨_, hd, ?_⟩
    change t * ((D s - s*Real.log s) * 1) ≤ -|t| * D s
    rw [abs_of_neg h, neg_neg, mul_one]
    exact mul_le_mul_of_nonpos_left hle h.le
  · have ht₁ : HasDerivAt (fun u : ℝ => 1-|u|) (-1) t := by
      apply ((hasDerivAt_id' t).const_sub 1).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with u hu
      simp [abs_of_pos hu]
    have hd := (Q_deriv hs).comp t ht₁
    refine ⟨_, hd, ?_⟩
    change t * ((D s - s*Real.log s) * (-1)) ≤ -|t| * D s
    rw [abs_of_pos h]
    linarith [mul_le_mul_of_nonneg_left hle h.le]

theorem cap_ray_slope (hi : x i = 0) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1)
    (hne : t ∉ ({0,1-2*faceDistance x,2*faceDistance x-1} : Finset ℝ)) :
    ∃ d, HasDerivAt (fun u => capped i (ray x (e i) u)) d t ∧
      t*d ≤ -reward i (ray x (e i) t) := by
  have h1 := abs_lt.mpr ht
  have h0 : t ≠ 0 := fun h => hne (by simp [h])
  have neq : 1-|t| ≠ 2*faceDistance x := by
    intro he
    apply hne
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at he; exact .inr (.inl (by linarith))
    · rw [abs_of_nonpos h] at he; exact .inr (.inr (by linarith))
  have hh : Continuous (fun u : ℝ => 1-|u|) := continuous_const.sub continuous_id.abs
  have ha := (continuous_id.abs.tendsto t).eventually (gt_mem_nhds h1)
  rcases lt_or_gt_of_ne neq with h | h
  · obtain ⟨d,hd,hle⟩ := cap_slope h1 h0
    refine ⟨d,hd.congr_of_eventuallyEq ?_,hle.trans ?_⟩
    · filter_upwards [ha,(hh.tendsto t).eventually (gt_mem_nhds h)] with u hu hu'
      rw [cap_ray hi (t := u) (le_of_lt hu),min_eq_right (le_of_lt hu')]
    · rw [reward,distCoord,ray_i hi,distance_ray hi,neg_mul]
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
      exact D_mono (le_max_left _ _) (max_le (by linarith)
        (by linarith [min_le_right (faceDistance x) (1-|t|)])) (sub_le_self _ (abs_nonneg _))
  · refine ⟨0,(hasDerivAt_const t (Q (2*faceDistance x))).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [ha,(hh.tendsto t).eventually (lt_mem_nhds h)] with u hu hu'
      rw [cap_ray hi (t := u) (le_of_lt hu),min_eq_left (le_of_lt hu')]
    · rw [reward,distCoord,ray_i hi,distance_ray hi,
        max_eq_left (by linarith [min_le_left (faceDistance x) (1-|t|)]),D_zero]
      simp

theorem boundary_gain (hf : Smooth f) (hn : ∀ x ∈ cube n, 0 ≤ f x) (i : Fin n) :
    0 ≤ ∫ y, (capped i y * y i * grad f y i +
      f y * (capped i y - reward i y)) ∂Face.μ n := by
  let F (y : Space n) := capped i y * y i * grad f y i + f y * (capped i y - reward i y)
  have hc : Continuous F := (((capped_cont i).mul (continuous_apply i)).mul (hf.cgrad i)).add
    (hf.cont.mul ((capped_cont i).sub (reward_cont i)))
  apply Face.slice i hc
  intro x hx hi
  let z := ray x (e i)
  let P := fun t => capped i (z t) * t * f (z t)
  have hz : Continuous z := ray_cont _ _
  have hp : Continuous P :=
    (((capped_cont i).comp hz).mul continuous_id).mul (hf.cont.comp hz)
  have h : P 1 - P (-1) ≤ ∫ t in (-1:ℝ)..1, F (z t) := by
    refine sub_le_int hp (hc.comp hz) {0,1-2*faceDistance x,2*faceDistance x-1}
      (by norm_num) ?_
    intro t ht hne
    obtain ⟨d,hd,hle⟩ := cap_ray_slope hi ht hne
    have hD : HasDerivAt (fun u => f (z u)) (grad f (z t) i) t := along (hf.diff _)
    have hdc : HasDerivAt (fun u => capped i (z u)) d t := hd
    have hm : t*d ≤ -reward i (z t) := hle
    refine ⟨_, (hdc.mul (hasDerivAt_id' t)).mul hD, ?_⟩
    simp only [F, Function.comp_apply, Pi.mul_apply]
    rw [show z t i = t from ray_i hi t]
    linarith only [mul_le_mul_of_nonneg_left hm (hn _ (ray_mem hx hi (Ioo_subset_Icc_self ht)))]
  have hzero (t : ℝ) (ha : |t| = 1) : capped i (z t) = 0 := by
    unfold z
    rw [cap_ray hi ha.le,ha,sub_self,min_eq_right (by linarith [face_nn hx]),Q_zero]
  simp only [P,hzero 1 (by norm_num),hzero (-1) (by norm_num),zero_mul,sub_zero] at h
  exact h

end Midpoint
