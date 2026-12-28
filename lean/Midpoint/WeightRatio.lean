-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Linearization

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

def ratio (x y : ℝ) := (x-y)/(2-|x+y|)

theorem ratio_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |ratio x y| ≤ 1 := by
  have h : |x-y| ≤ 2 - |x+y| := by
    rcases abs_le.mp hx with ⟨hx₁,hx₂⟩
    rcases abs_le.mp hy with ⟨hy₁,hy₂⟩
    rcases le_total 0 (x+y) with ha | ha
    · rw [abs_of_nonneg ha]; exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonpos ha]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [ratio,abs_div,abs_of_nonneg ((abs_nonneg _).trans h)]
  rcases ((abs_nonneg _).trans h).eq_or_lt with he | he
  · simp [← he]
  exact (div_le_one he).mpr h

theorem ratio_int {x : ℝ} (hx : |x| < 1) :
    IntervalIntegrable (fun y => (ratio x y)^2) volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro y hy
  have h : 2-|x+y| ≠ 0 := by linarith [abs_add_le x y,abs_le.mpr hy]
  unfold ratio
  fun_prop

def ratioPrimitive (x y : ℝ) :=
  y+4*(1-x)*Real.log (2-x-y) + 4*(1-x)^2/(2-x-y)

theorem ratio_half {x : ℝ} (hx : |x| < 1) :
    (∫ y in -x..1, (ratio x y)^2) =
      1+x+4*(1-x)-2*(1-x)^2 - 4*(1-x)*Real.log (2/(1-x)) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
  have hs : -x ≤ 1 := by linarith
  have hi := (ratio_int hx).mono_set (show uIcc (-x) 1 ⊆ uIcc (-1:ℝ) 1 by
    rw [uIcc_of_le hs,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by linarith))
  have hc : ContinuousOn (ratioPrimitive x) (Icc (-x) 1) := by
    intro y hy
    have h : 2-x-y ≠ 0 := by linarith [hy.2]
    unfold ratioPrimitive
    fun_prop
  have hd : ∀ y ∈ Ioo (-x) 1, HasDerivAt (ratioPrimitive x) ((ratio x y)^2) y := by
    intro y hy
    have h : 2-x-y ≠ 0 := by linarith [hy.2]
    have hr := (hasDerivAt_id' y).const_sub (2-x)
    have he := ((hasDerivAt_id' y).add ((hr.log h).const_mul (4*(1-x)))).add
      ((hasDerivAt_const y (4*(1-x)^2)).div hr h)
    refine he.congr_deriv ?_
    rw [ratio,abs_of_pos (by linarith [hy.1] : 0 < x+y),← sub_sub]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc hd hi,
    ratioPrimitive,ratioPrimitive,show 2-x-1 = 1-x by ring,show 2-x- -x = 2 by ring,
    Real.log_div (by norm_num) (sub_pos.mpr h₂).ne']
  have hp := sub_pos.mpr h₂
  field_simp
  ring

theorem weight_ratio {x : ℝ} (hx : |x| < 1) :
    W x = 3 * (x^2 - (2:ℝ)⁻¹ * ∫ y in (-1:ℝ)..1, (ratio x y)^2) := by
  have hn : |-x| < 1 := by rwa [abs_neg]
  have h₁ : (-1:ℝ) ≤ -x := by linarith [(abs_lt.mp hx).2]
  have h₂ : -x ≤ 1 := by linarith [(abs_lt.mp hx).1]
  have hi := ratio_int hx
  have he : (∫ y in (-1:ℝ)..-x, (ratio x y)^2) = ∫ y in - -x..1, (ratio (-x) y)^2 := by
    have h := intervalIntegral.integral_comp_neg (a := - -x) (b := 1)
      (fun y => (ratio x y)^2)
    rw [neg_neg (-x)] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro y _
    simp only [ratio,show -x+y = -(x+ -y) by ring,show -x-y = -(x- -y) by ring,
      abs_neg,neg_div,neg_sq]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (show uIcc (-1) (-x) ⊆ uIcc (-1:ℝ) 1 by
      rw [uIcc_of_le h₁,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact Icc_subset_Icc_right h₂))
    (hi.mono_set (show uIcc (-x) 1 ⊆ uIcc (-1:ℝ) 1 by
      rw [uIcc_of_le h₂,uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact Icc_subset_Icc_left h₁)), he,ratio_half hn,ratio_half hx,W]
  simp only [sub_neg_eq_add]
  ring

end Midpoint
