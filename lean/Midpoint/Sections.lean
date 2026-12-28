-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

/-- Fix all but the i-th coordinate. -/
def lineSet (K : Set (Space n)) (i : Fin n) (x : Space n) : Set ℝ :=
  {t : ℝ | Function.update x i t ∈ K}

theorem lineSet_sub (hq : K ⊆ cube n) (i : Fin n) (x : Space n) :
    lineSet K i x ⊆ Icc (-1) 1 := by
  intro t ht
  have h := (Face.bounds (hq (show Function.update x i t ∈ K from ht)) i).1
  simpa [abs_le] using h

theorem lineSet_convex (hK : Body K) (i : Fin n) (x : Space n) :
    Convex ℝ (lineSet K i x) := by
  intro t ht u hu a b ha hb hab
  have h := hK.convex (show Function.update x i t ∈ K from ht)
    (show Function.update x i u ∈ K from hu) ha hb hab
  suffices he : Function.update x i (a • t + b • u) =
      a • Function.update x i t + b • Function.update x i u by
    change Function.update x i (a • t + b • u) ∈ K
    rwa [he]
  ext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj,← add_mul,hab]

theorem lineSet_reflect (hu : unconditional K) (i : Fin n) (x : Space n) {u : ℝ}
    (h : u ∈ lineSet K i x) : -u ∈ lineSet K i x := by
  apply hu (Function.update x i u) h (Function.update x i (-u))
  intro j
  by_cases hj : j = i <;> simp [hj]

theorem lineSet_shape (hK : Body K) (hq : K ⊆ cube n) (hu : unconditional K)
    (i : Fin n) (x : Space n) :
    B K i x ∈ Icc (0:ℝ) 1 ∧
    ((lineSet K i x = ∅ ∧ B K i x = 0) ∨ lineSet K i x = Icc (-B K i x) (B K i x)) := by
  change volume.real (lineSet K i x) / 2 ∈ _ ∧ _
  rcases (lineSet K i x).eq_empty_or_nonempty with h | h
  · have hb : B K i x = 0 := by change volume.real (lineSet K i x) / 2 = 0; simp [h]
    exact ⟨by simp [h],Or.inl ⟨h,hb⟩⟩
  have hcl : IsClosed (lineSet K i x) :=
    hK.compact.isClosed.preimage (show Continuous (fun t => Function.update x i t) by fun_prop)
  have hco := isCompact_Icc.of_isClosed_subset hcl (lineSet_sub hq i x)
  obtain ⟨b,hb,hmax⟩ := hco.exists_isMaxOn h continuous_id.continuousOn
  have hm : ∀ t ∈ lineSet K i x, t ≤ b := fun _ ht => hmax ht
  have hneg := lineSet_reflect hu i x hb
  have hpos : 0 ≤ b := by linarith [hm _ hneg]
  have he : lineSet K i x = Icc (-b) b := by
    refine Subset.antisymm (fun t ht => ⟨?_,hm t ht⟩) ?_
    · linarith [hm _ (lineSet_reflect hu i x ht)]
    · rw [← segment_eq_Icc (by linarith : -b ≤ b)]
      exact (lineSet_convex hK i x).segment_subset hneg hb
  have hB : volume.real (lineSet K i x) / 2 = b := by
    rw [he,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  have hb' : B K i x = b := hB
  rw [hb',hB]
  exact ⟨⟨hpos,(lineSet_sub hq i x hb).2⟩,Or.inr he⟩

theorem B_meas (hK : Body K) (i : Fin n) : Measurable (B K i) := by
  have h := hK.compact.measurableSet.preimage
    (show Measurable (fun p : Space n × ℝ => Function.update p.1 i p.2) from measurable_update')
  exact (measurable_measure_prodMk_left (ν := volume) h).ennreal_toReal.div_const 2

def lineCost (K : Set (Space n)) (i : Fin n) (x : Space n) : ℝ := 3 * U (B K i x)

theorem cost_meas (hK : Body K) (i : Fin n) : Measurable (lineCost K i) :=
  measurable_const.mul (U_continuous.measurable.comp (B_meas hK i))

theorem cost_int (hK : Body K) (hq : K ⊆ cube n) (hu : unconditional K)
    (i : Fin n) {μ : Measure (Space n)} [IsFiniteMeasure μ] : Integrable (lineCost K i) μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (show ContinuousOn (fun t => 3 * U t) _ from (continuous_const.mul U_continuous).continuousOn)
  exact bound_int (cost_meas hK i) (C := C) fun x => hC _ (lineSet_shape hK hq hu i x).1

theorem weight_on_line (hK : Body K) (hq : K ⊆ cube n) (hu : unconditional K)
    (i : Fin n) (x : Space n) :
    (∫ t in lineSet K i x, W t ∂Face.marginal) = -lineCost K i x := by
  obtain ⟨hb,h⟩ := lineSet_shape hK hq hu i x
  rw [lineCost,← primitive_eval hb.1 hb.2,neg_neg]
  rcases h with ⟨h,h'⟩ | h
  · simp [h,h']
  rw [Face.marginal,Measure.restrict_smul,Measure.restrict_restrict
    (show MeasurableSet (lineSet K i x) by rw [h]; exact measurableSet_Icc),
    inter_eq_left.mpr (lineSet_sub hq i x),integral_smul_measure, h,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith [hb.1] : -B K i x ≤ B K i x),
    even_integral hb.1 (weight_continuous.intervalIntegrable _ _) (fun t _ => weight_even t)]
  simp

theorem M_coord (hK : Body K) (hq : K ⊆ cube n) (hu : unconditional K)
    (i : Fin n) :
    (∫ x in cube n \ K, W (x i) ∂Face.μ n) = ∫ x, lineCost K i x ∂Face.μ n := by
  have hc : Continuous (fun x : Space n => W (x i)) := weight_continuous.comp (continuous_apply i)
  have hi : Integrable (fun x : Space n => W (x i)) (Face.μ n) := Face.int hc
  have h0 : (∫ x in cube n, W (x i) ∂Face.μ n) = 0 := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero ((Face.ae_cube n).mono
      fun _ h h' => (h' h).elim),Face.int_coord i weight_continuous,weight_mean_zero,mul_zero]
  rw [setIntegral_sdiff hK.compact.measurableSet hi.integrableOn hq, h0,zero_sub,
    ← integral_indicator hK.compact.measurableSet,Face.μ,
    ← refresh_integral i (hc.measurable.indicator hK.compact.measurableSet)
      (hi.indicator hK.compact.measurableSet),← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  have he : (fun t => K.indicator (fun y => W (y i)) (Function.update x i t)) =
      (lineSet K i x).indicator W := by
    ext t
    by_cases h : Function.update x i t ∈ K <;> simp [lineSet,indicator,h]
  rw [he,integral_indicator (show MeasurableSet (lineSet K i x) from
    hK.compact.measurableSet.preimage (by fun_prop)),weight_on_line hK hq hu,neg_neg]

theorem M_eq_cost (hK : Body K) (hq : K ⊆ cube n) (hu : unconditional K) :
    M K = ∑ i, ∫ x, lineCost K i x ∂Face.μ n := by
  rw [M,uniform_cube_eq,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => M_coord hK hq hu i
  · intro i _
    exact (Face.int (weight_continuous.comp (continuous_apply i))).restrict

end Midpoint
