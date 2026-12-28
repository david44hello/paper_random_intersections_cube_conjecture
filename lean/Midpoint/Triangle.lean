-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Acceptance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint

/-- Density of the midpoint of two scalar uniform variables. -/
def triangular : Measure ℝ := volume.withDensity fun s => ENNReal.ofReal (1-|s|)

def endpointPair (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (1-|p.1|)*p.2, p.1 - (1-|p.1|)*p.2)

@[fun_prop] theorem endpointPair_cont : Continuous endpointPair := by
  unfold endpointPair
  fun_prop

theorem triangular_ae : ∀ᵐ s ∂triangular, |s| < 1 := by
  rw [triangular,ae_withDensity_iff (by fun_prop)]
  filter_upwards with s hs
  exact lt_of_sub_pos (ENNReal.ofReal_pos.mp (pos_of_ne_zero hs))

theorem marginal_ae : ∀ᵐ z ∂Face.marginal, z ∈ Icc (-1:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _)

theorem endpointPair_iff {s z : ℝ} (hs : |s| < 1) :
    endpointPair (s,z) ∈ Icc (-1) 1 ×ˢ Icc (-1) 1 ↔ z ∈ Icc (-1) 1 := by
  constructor
  · rintro ⟨h,k⟩
    exact pairTest_subset hs le_rfl le_rfl ⟨abs_le.mpr h,abs_le.mpr k⟩
  · intro hz
    have h : |(1-|s|)*z| ≤ 1-|s| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.le)]
      exact mul_le_of_le_one_right (by linarith) (abs_le.mpr hz)
    have h' := abs_le.mp h
    have ha := le_abs_self s
    have hb := neg_le_abs s
    change s+(1-|s|)*z ∈ Icc (-1) 1 ∧ s-(1-|s|)*z ∈ Icc (-1) 1
    simp only [mem_Icc]
    constructor <;> constructor <;> linarith

theorem affine_lintegral {a : ℝ} (ha : 0 < a) (b : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ z, g (b+a*z)) = (ENNReal.ofReal a)⁻¹ * ∫⁻ x, g x := by
  change (∫⁻ z, (fun t : ℝ => g (b+t)) (a • z)) = _
  rw [← lintegral_map (f := fun t : ℝ => g (b+t)) (g := fun z : ℝ => a • z) (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ ha.ne',
    lintegral_smul_measure, lintegral_add_left_eq_self g]
  simp [abs_of_pos ha, ENNReal.ofReal_inv_of_pos ha]


theorem integrate_midpoint {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hout : ∀ x y, 1 < |(x+y)/2| → g (x,y) = 0) :
    (∫⁻ s, ENNReal.ofReal (1-|s|) * ∫⁻ z, g (endpointPair (s,z))) =
      (2:ℝ≥0∞)⁻¹ * ∫⁻ p, g p := by
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ x : ℝ, g (x,2*s-x) := by
      apply lintegral_congr_ae
      filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (-1:ℝ)] with s h₁ h₂
      by_cases h : |s| < 1
      · have he : (fun z => g (endpointPair (s,z))) =
            fun z => (fun x => g (x,2*s-x)) (s+(1-|s|)*z) := by
          funext z
          simp only [endpointPair]
          ring_nf
        rw [he,affine_lintegral (g := fun x => g (x,2*s-x)) (sub_pos.mpr h) s (by fun_prop),
          ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
            ENNReal.ofReal_ne_top,one_mul]
      · have hs : 1 < |s| := lt_of_le_of_ne (le_of_not_gt h) (by
          rcases le_total 0 s with h | h
          · rwa [abs_of_nonneg h,ne_comm]
          · rw [abs_of_nonpos h]; intro h'; apply h₂; linarith)
        have hz : ∀ x, g (x,2*s-x) = 0 := fun x => hout x _ (by
          rw [show (x+(2*s-x))/2 = s by ring]; exact hs)
        simp [hz,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hs.le)]
    _ = ∫⁻ x : ℝ, ∫⁻ s : ℝ, g (x,2*s-x) :=
      lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)
    _ = _ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        lintegral_prod _ hg.aemeasurable, ← lintegral_const_mul' _ _ (by finiteness)]
      apply lintegral_congr
      intro x
      simpa [sub_eq_neg_add] using affine_lintegral (a := 2) (by norm_num) (-x)
        (g := fun y => g (x,y)) (by fun_prop)

theorem endpointPair_preserving :
    MeasurePreserving endpointPair (triangular.prod Face.marginal)
      (Face.marginal.prod Face.marginal) := by
  refine ⟨endpointPair_cont.measurable,Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  let I := Icc (-1:ℝ) 1
  let S := I ×ˢ I
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let g := S.indicator f
  have hg : Measurable g := hf.indicator hS
  have hout : ∀ x y, 1 < |(x+y)/2| → g (x,y) = 0 := by
    intro x y hxy
    apply indicator_of_notMem
    rintro ⟨⟨ha,hb⟩,hc,hd⟩
    exact hxy.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [lintegral_map hf endpointPair_cont.measurable, Face.marginal,Measure.prod_smul_right,
    Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_restrict]
  simp only [lintegral_smul_measure,smul_eq_mul]
  congr 1
  rw [← lintegral_indicator hS, ← show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← integrate_midpoint hg hout,lintegral_prod _ (by fun_prop),
    triangular, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by apply Measurable.lintegral_prod_right; exact hf.comp endpointPair_cont.measurable)]
  apply lintegral_congr
  intro s
  rw [Pi.mul_apply]
  by_cases hs : |s| < 1
  · rw [← lintegral_indicator measurableSet_Icc]
    congr 1
    apply lintegral_congr
    intro z
    simp only [indicator, g, S, I, endpointPair_iff hs]
  · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt hs))]

instance : IsProbabilityMeasure triangular where
  measure_univ := by
    have h := congrArg (fun ν : Measure (ℝ × ℝ) => ν univ) endpointPair_preserving.map_eq
    have hu : (triangular.prod Face.marginal) univ = 1 := by
      simpa [Measure.map_apply endpointPair_cont.measurable] using h
    rwa [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Face.marginal), mul_one] at hu

end Midpoint
