-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.StrongPivot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

def nearScatter (K : Set (Space n)) (i : Fin n) (δ : ℝ) (s : Space n) (a : ℝ) :=
  ∫ z, let b := B K i (s+offset s z)
       let c := B K i (s-offset s z)
       if 1-δ ≤ b ∧ 1-δ ≤ c then (b+c-a)^2 else 0
    ∂Face.μ n

theorem scatter_le_gain (hK : Inside K) (i : Fin n) (s : Space n)
    {δ v t : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hv : ∀ a, v ≤ nearScatter K i δ s a) (ht : t ∈ Icc (1/2) (1-2*δ)) :
    v/(8*(1-t)^2) ≤ pivotGainAt K i (Function.update s i t) := by
  let H := insideFiber K (Function.update s i t)
  let a := rootPivot H i
  have hp : 0 < 8*(1-t)^2 := by
    have : 0 < 1-t := by linarith [ht.2]
    positivity
  refine (div_le_div_of_nonneg_right (hv (2*t+2*(1-t)*a)) hp.le).trans ?_
  rw [nearScatter,← integral_div]
  have hj : UnitTest (pivotSquare H i) := pivotSquare_unit (insideFiber_meas hK.body _) i
  refine le_trans ?_ (pivotGainAt_lower hK.body i _)
  apply integral_mono_of_nonneg _ hj.int
  · filter_upwards [Face.ae_cube n] with z hz
    dsimp only
    split
    · rename_i h
      have hr := lineRate_section hK i s hz
        (show |t| < 1 from abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩)
      change _ ≤ lineRate K i (Function.update s i t) z * (lineRate K i (Function.update s i t) z-a)^2
      rw [hr]
      exact near_pair_gain hd hd' ⟨h.1,(hK.range i _).2⟩ ⟨h.2,(hK.range i _).2⟩ ht a
    rw [zero_div]
    exact hj.lo z
  filter_upwards with z
  dsimp only
  split <;> positivity

theorem log_band {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4) (v : ℝ) :
    (∫ t in Icc (1/2) (1-2*δ), v/(8*(1-t)^2) ∂triangular) = v/8 * Real.log (1/(4*δ)) := by
  let I := Icc (1/2:ℝ) (1-2*δ)
  have hle : 1/2 ≤ 1-2*δ := by linarith
  have he : (∫ t in I, v/(8*(1-t)^2) ∂triangular) = ∫ t in I, (v/8) * (1-t)⁻¹ := by
    rw [← integral_indicator (show MeasurableSet I from measurableSet_Icc),triangular,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ =>
        ENNReal.ofReal_lt_top),← integral_indicator (show MeasurableSet I from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t ∈ I
    · have hp : 0 < 1-t := by linarith [h.2]
      rw [indicator_of_mem h,indicator_of_mem h,abs_of_nonneg (by linarith [h.1] : 0 ≤ t),
        ENNReal.toReal_ofReal hp.le,smul_eq_mul]
      field_simp
    simp [h]
  have hc : ContinuousOn (fun t : ℝ => (1-t)⁻¹) (uIcc (1/2) (1-2*δ)) := by
    rw [uIcc_of_le hle]
    intro t ht
    have hp : 1-t ≠ 0 := by linarith [ht.2]
    fun_prop
  have hder (t) (ht : t ∈ uIcc (1/2) (1-2*δ)) :
      HasDerivAt (fun u => -Real.log (1-u)) ((1-t)⁻¹) t := by
    rw [uIcc_of_le hle] at ht
    have hp : 1-t ≠ 0 := by linarith [ht.2]
    simpa [neg_div] using! (((hasDerivAt_id' t).const_sub 1).log hp).neg
  rw [he,integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable,sub_sub_cancel,
    show 1/(4*δ) = (1-1/2)/(2*δ) by field_simp; ring,
    Real.log_div (by norm_num) (by positivity)]
  ring

theorem pivotGainAt_meas (hK : Body K) (i : Fin n) : Measurable (pivotGainAt K i) :=
  (fiberPivot_meas hK i).sub (measurable_const.mul (log_section (lineRate_test hK i)).1)

/-- The logarithmic coefficient is independent of dimension. The function v must be
nonnegative, integrable under `centers n`, and a lower bound for the conditional
scatter about every center. -/
theorem near_gain (hK : Inside K) (i : Fin n) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (v : Density n) (hv : Integrable v (centers n)) (hp : ∀ s, 0 ≤ v s)
    (hl : ∀ s a, v s ≤ nearScatter K i δ s a) :
    (∫ s, v s ∂centers n)/8 * Real.log (1/(4*δ)) ≤ varianceGain K i := by
  obtain ⟨hi,he⟩ := pivotGainAt_int hK.body i
  have hm := pivotGainAt_meas hK.body i
  have hj := ((refresh_preserving (μ := triangular) i).integrable_comp hm.aestronglyMeasurable).mpr hi
  rw [← he,← integral_div,← integral_mul_const,centers,← refresh_integral i hm hi]
  apply integral_mono_ae ((hv.div_const _).mul_const _) hj.integral_prod_left
  filter_upwards [hj.prod_right_ae] with s hs
  rw [← log_band hd hd']
  have hs' : Integrable (fun t => pivotGainAt K i (Function.update s i t)) triangular := hs
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (1/2) (1-2*δ)) hs'
    (ae_of_all _ (fun _ => pivotGainAt_nonneg hK.body i _)))
  refine integral_mono_of_nonneg ?_ hs'.integrableOn ?_
  · exact ae_of_all _ fun _ => div_nonneg (hp _) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact scatter_le_gain hK i s hd hd' (hl s) ht

end Midpoint
