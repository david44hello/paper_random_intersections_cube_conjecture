-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ProductLaw
public import Midpoint.SharpScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure α} {ν : Measure β} {ξ : Measure γ}

theorem bound_int [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g)
    {C : ℝ} (h : ∀ x, |g x| ≤ C) : Integrable g μ := by
  refine (integrable_const C).mono' hg.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h x

theorem real_section [IsFiniteMeasure ν] {S : Set (α × β)} (h : MeasurableSet S) :
    Measurable fun x => ν.real (Prod.mk x ⁻¹' S) :=
  (measurable_measure_prodMk_left h).ennreal_toReal

theorem integral_section [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (h : MeasurableSet S) :
    (∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ) = (μ.prod ν).real S := by
  rw [← integral_indicator_one h,integral_prod _ (by exact (integrable_const (1:ℝ)).indicator h)]
  apply integral_congr_ae
  filter_upwards with x
  exact (integral_indicator_one (μ := ν) (measurable_prodMk_left h)).symm

theorem preimage_real {p : α → β} (hp : MeasurePreserving p μ ν) {S : Set β}
    (h : MeasurableSet S) : μ.real (p ⁻¹' S) = ν.real S := by
  rw [Measure.real,Measure.real,← hp.map_eq,Measure.map_apply hp.measurable h]

theorem variance_congr {f g : α → ℝ} (h : f =ᵐ[μ] g) : variance μ f = variance μ g := by
  rw [variance,variance,integral_congr_ae h]
  exact integral_congr_ae (h.mono fun x hx => by dsimp; rw [hx])

theorem variance_transfer {p : α → β} (hp : MeasurePreserving p μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    variance μ (fun x => g (p x)) = variance ν g := by
  rw [variance,variance,transfer hp hg]
  exact transfer hp (f := fun y => (g y - ∫ t, g t ∂ν)^2) (by fun_prop)

theorem mass_radius {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    Face.marginal.real (Icc (-b) b) = b := by
  have hs : Icc (-b) b ⊆ Icc (-1) 1 := Icc_subset_Icc (neg_le_neg hb.2) hb.2
  rw [Face.marginal,Measure.real,smul_apply,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr hs,smul_eq_mul, ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hb.1])]
  ring

def pairProb (b c s : ℝ) : ℝ := Face.marginal.real (pairTest s b c)

theorem pair_preimage (s b c : ℝ) :
    pairTest s b c = Prod.mk s ⁻¹' (endpointPair ⁻¹' (Icc (-b) b ×ˢ Icc (-c) c)) := by
  ext z
  simp [pairTest,endpointPair,abs_le]
  tauto

@[fun_prop] theorem measurable_pairProb (b c : ℝ) : Measurable (pairProb b c) := by
  unfold pairProb
  simp_rw [pair_preimage]
  exact real_section ((measurableSet_Icc.prod measurableSet_Icc).preimage
    endpointPair_cont.measurable)

theorem pair_mean {b c : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ s, pairProb b c s ∂triangular) = b*c := by
  have h : MeasurableSet (Icc (-b) b ×ˢ Icc (-c) c) := measurableSet_Icc.prod measurableSet_Icc
  unfold pairProb
  simp_rw [pair_preimage]
  rw [integral_section (h.preimage endpointPair_cont.measurable),preimage_real endpointPair_preserving h,
    measureReal_prod_prod,mass_radius hb,mass_radius hc]

theorem even_integral {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : IntervalIntegrable f volume (-a) a) (he : ∀ x ∈ Ioo 0 a, f (-x) = f x) :
    (∫ x in -a..a, f x) = 2 * ∫ x in 0..a, f x := by
  have hl := hi.mono_set (show uIcc (-a) 0 ⊆ uIcc (-a) a by
    rw [uIcc_of_le (neg_nonpos.mpr ha),uIcc_of_le (by linarith : -a ≤ a)]
    exact Icc_subset_Icc_right ha)
  have hr := hi.mono_set (show uIcc 0 a ⊆ uIcc (-a) a by
    rw [uIcc_of_le ha,uIcc_of_le (by linarith : -a ≤ a)]
    exact Icc_subset_Icc_left (neg_nonpos.mpr ha))
  have h : (∫ x in 0..a, f (-x)) = ∫ x in 0..a, f x := by
    apply intervalIntegral.integral_congr_uIoo
    rwa [uIoo_of_le ha]
  rw [intervalIntegral.integral_comp_neg,neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,h,two_mul]

theorem pair_variance {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    variance triangular (pairProb b c) = intervalVariance b c := by
  let f := fun s => (ENNReal.ofReal (1-|s|)).toReal * (pairProb b c s - b*c)^2
  have hfm : Measurable f := by unfold f; fun_prop
  have hfi : IntervalIntegrable f volume (-1) 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).2
    apply bound_int hfm (C := 1)
    intro s
    have h₁ : (ENNReal.ofReal (1-|s|)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := 1))
        (ENNReal.ofReal_le_ofReal (sub_le_self 1 (abs_nonneg s)))
    have h₂ : 0 ≤ pairProb b c s := measureReal_nonneg
    have h₃ : pairProb b c s ≤ 1 := measureReal_le_one
    have h₄ : b*c ≤ 1 := (mul_le_of_le_one_right hb hc).trans (hbc.trans hc)
    have h₅ := mul_nonneg hb (hb.trans hbc)
    dsimp [f]
    rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
    refine (mul_le_of_le_one_left (sq_nonneg _) h₁).trans ?_
    rw [← one_pow 2, sq_le_sq,abs_one]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : ∀ s ∈ Ioo (0:ℝ) 1, f (-s) = f s := by
    intro s hs
    have ha : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
    simp only [f,pairProb,abs_neg,pairTest_ordered ha hb hbc hc,
      pairTest_ordered (show |-s| < 1 by rwa [abs_neg]) hb hbc hc]
  rw [variance,pair_mean ⟨hb,hbc.trans hc⟩ ⟨hb.trans hbc,hc⟩,
    triangular,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change (∫ s, f s) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-1:ℝ) 1) (by
      intro s hs
      have h : ¬|s| ≤ 1 := fun h => hs (abs_le.mp h)
      simp [f,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    even_integral zero_le_one hfi he, ← pairTest_variance hb hbc hc]
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  rw [sub_self,sub_zero] at hs
  rw [← hs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro z hz
  dsimp only [f,pairProb]
  rw [abs_of_pos (sub_pos.mpr hz.2),sub_sub_cancel,ENNReal.toReal_ofReal hz.1.le]
  ring

theorem pair_variance_bound {b c : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    variance triangular (pairProb b c) ≤ U b + U c := by
  rcases le_total b c with h | h
  · rw [pair_variance hb.1 h hc.2]; exact two_endpoints hb.1 h hc.2
  have he : pairProb b c =ᵐ[triangular] pairProb c b :=
    triangular_ae.mono fun _ hs => pairTest_symm hs hb.2 hc.2
  rw [variance_congr he,pair_variance hc.1 h hb.2,add_comm]
  exact two_endpoints hc.1 h hb.2

end Midpoint
