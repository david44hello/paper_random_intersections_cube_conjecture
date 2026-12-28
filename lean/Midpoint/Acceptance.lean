-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.IntervalIntegral
public import Midpoint.Support.CubeLocal.Proofs.Face.Base

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint

def pairTest (s b c : ℝ) : Set ℝ :=
  {z | |s + (1-|s|)*z| ≤ b ∧ |s - (1-|s|)*z| ≤ c}

def lowerEnd (s b c : ℝ) := max (-b-s) (s-c)
def upperEnd (s b c : ℝ) := min (b-s) (s+c)

theorem pairTest_interval {s : ℝ} (hs : |s| < 1) (b c : ℝ) :
    pairTest s b c = Icc (lowerEnd s b c / (1-|s|)) (upperEnd s b c / (1-|s|)) := by
  have hp := sub_pos.mpr hs
  ext z
  simp only [pairTest,mem_ofPred_eq,abs_le,mem_Icc,div_le_iff₀ hp,le_div_iff₀ hp,
    lowerEnd,upperEnd,max_le_iff,le_min_iff]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact
    ⟨⟨by linarith, by linarith⟩,by linarith,by linarith⟩

theorem pairTest_subset {s b c : ℝ} (hs : |s| < 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    pairTest s b c ⊆ Icc (-1) 1 := by
  rintro z ⟨h,k⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨k₁,k₂⟩ := abs_le.mp k
  have hp := sub_pos.mpr hs
  suffices h : (1-|s|)*(-1) ≤ (1-|s|)*z ∧ (1-|s|)*z ≤ (1-|s|)*1 from
    ⟨(mul_le_mul_iff_right₀ hp).mp h.1,(mul_le_mul_iff_right₀ hp).mp h.2⟩
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at h₁ h₂ k₁ k₂ ⊢
    constructor <;> linarith
  · rw [abs_of_nonpos h] at h₁ h₂ k₁ k₂ ⊢
    constructor <;> linarith

theorem width_formula {b c : ℝ} (hbc : b ≤ c) (s : ℝ) :
    upperEnd s b c - lowerEnd s b c = min (2*b) (b+c-2*|s|) := by
  unfold upperEnd lowerEnd
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h,min_eq_left (by linarith : b-s ≤ s+c)]
    rcases le_total (-b-s) (s-c) with h₁ | h₁
    · rw [max_eq_right h₁,min_eq_right (by linarith)]; ring
    · rw [max_eq_left h₁,min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h,max_eq_left (by linarith : s-c ≤ -b-s)]
    rcases le_total (b-s) (s+c) with h₁ | h₁
    · rw [min_eq_left h₁,min_eq_left (by linarith)]; ring
    · rw [min_eq_right h₁,min_eq_right (by linarith)]; ring

theorem width_swap (s b c : ℝ) :
    upperEnd s b c - lowerEnd s b c = upperEnd s c b - lowerEnd s c b := by
  have h₁ : lowerEnd s c b = -upperEnd s b c := by
    unfold lowerEnd upperEnd
    rcases le_total (b-s) (s+c) with h | h
    · rw [min_eq_left h,max_eq_right (by linarith)]; ring
    · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  have h₂ : upperEnd s c b = -lowerEnd s b c := by
    unfold lowerEnd upperEnd
    rcases le_total (-b-s) (s-c) with h | h
    · rw [max_eq_right h,min_eq_left (by linarith)]; ring
    · rw [max_eq_left h,min_eq_right (by linarith)]; ring
  rw [h₁,h₂]; ring

theorem pairTest_measure {s b c : ℝ} (hs : |s| < 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    Face.marginal.real (pairTest s b c) =
      max (upperEnd s b c - lowerEnd s b c) 0 / (2*(1-|s|)) := by
  have hmeas : MeasurableSet (pairTest s b c) := by rw [pairTest_interval hs]; exact measurableSet_Icc
  have hvol : Face.marginal.real (pairTest s b c) = volume.real (pairTest s b c) / 2 := by
    rw [Face.marginal,Measure.real,smul_apply,Measure.restrict_apply hmeas,
      inter_eq_left.mpr (pairTest_subset hs hb hc),smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_inv,ENNReal.toReal_ofNat,Measure.real]
    ring
  rw [hvol,pairTest_interval hs,Real.volume_real_Icc,← sub_div]
  have hp := sub_pos.mpr hs
  rcases le_total 0 (upperEnd s b c - lowerEnd s b c) with h | h
  · rw [max_eq_left (div_nonneg h hp.le),max_eq_left h]
    field_simp
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hp.le),max_eq_right h]
    simp

theorem pairTest_ordered {s b c : ℝ} (hs : |s| < 1) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) :
    Face.marginal.real (pairTest s b c) = testProb b c (1-|s|) := by
  rw [pairTest_measure hs (hbc.trans hc) hc,width_formula hbc]
  unfold testProb
  have hp := sub_pos.mpr hs
  by_cases h : 2*b ≤ b+c-2*|s|
  · rw [min_eq_left h,max_eq_left (by linarith : 0 ≤ 2*b),
      max_eq_left (by linarith),max_eq_left (by linarith)]
    field_simp
    ring
  rw [min_eq_right (le_of_not_ge h)]
  by_cases h' : 0 ≤ b+c-2*|s|
  · rw [max_eq_left h',max_eq_left (by linarith),max_eq_right (by linarith)]
    field_simp
    ring
  rw [max_eq_right (le_of_not_ge h'),max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem pairTest_symm {s b c : ℝ} (hs : |s| < 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    Face.marginal.real (pairTest s b c) = Face.marginal.real (pairTest s c b) := by
  rw [pairTest_measure hs hb hc,pairTest_measure hs hc hb,width_swap]

end Midpoint
