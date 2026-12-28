-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Fibers
public import Midpoint.Absorption
public import Midpoint.QuartileExistence

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def retention (S : Set (Space n)) (i : Fin n) (x : Space n) :=
  Face.marginal.real (lineSet S i x)

theorem retention_meas {S : Set (Space n)} (h : MeasurableSet S) (i : Fin n) :
    Measurable (retention S i) :=
  real_section (h.preimage (show Measurable (fun p : Space n × ℝ =>
    Function.update p.1 i p.2) from measurable_update'))

theorem retention_range (S : Set (Space n)) (i : Fin n) (x : Space n) :
    retention S i x ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩

theorem retention_inside (hK : Inside K) (i : Fin n) : retention K i = B K i := by
  funext x
  unfold retention
  obtain ⟨hb,h⟩ := hK.shape i x
  rcases h with ⟨h,h'⟩ | h
  · simp [h,h']
  rw [h,mass_radius hb]

theorem retention_update (S : Set (Space n)) (i : Fin n) (x : Space n) (t : ℝ) :
    retention S i (Function.update x i t) = retention S i x := by
  simp [retention,lineSet]

theorem B_update (K : Set (Space n)) (i : Fin n) (x : Space n) (t : ℝ) :
    B K i (Function.update x i t) = B K i x := by
  simp [B]

theorem average_line {S : Set (Space n)} (hS : MeasurableSet S)
    (i : Fin n) {f : Space n → ℝ} (hf : Measurable f) (hi : Integrable f (Face.μ n))
    (he : ∀ x t, f (Function.update x i t) = f x) :
    (∫ x in S, f x ∂Face.μ n) = ∫ x, retention S i x * f x ∂Face.μ n := by
  rw [← integral_indicator hS,Face.μ,← refresh_integral i (hf.indicator hS) (hi.indicator hS)]
  apply integral_congr_ae
  filter_upwards with x
  have hh : (fun t => S.indicator f (Function.update x i t)) =
      (lineSet S i x).indicator (fun _ => f x) := by
    ext t
    by_cases h : Function.update x i t ∈ S <;> simp [indicator,lineSet,h,he]
  rw [hh,integral_indicator_const _ (show MeasurableSet (lineSet S i x)
    from hS.preimage (by fun_prop))]
  rfl

theorem B_mean (hK : Inside K) (i : Fin n) :
    (∫ x, B K i x ∂Face.μ n) = 1 - loss K := by
  have h := average_line hK.body.compact.measurableSet i (f := fun _ => 1)
    measurable_const (integrable_const _) (fun _ _ => rfl)
  simpa [retention_inside hK,mass_loss hK.body hK.sub] using h.symm

theorem indicator_variance {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) :
    variance μ (S.indicator 1) = μ.real S * (1 - μ.real S) := by
  have hm : Measurable (S.indicator (1 : α → ℝ)) := measurable_one.indicator hS
  have hL : MemLp (S.indicator (1 : α → ℝ)) 2 μ := (memLp_const (1:ℝ)).indicator hS.nullMeasurableSet
  have he : (S.indicator (1 : α → ℝ))^2 = S.indicator 1 := by
    ext x
    by_cases h : x ∈ S <;> simp [h]
  rw [variance,← ProbabilityTheory.variance_eq_integral hm.aemeasurable,
    ProbabilityTheory.variance_eq_sub hL,he,integral_indicator_one hS]
  ring

/-- Product variance bound, with each charge integrated only on accepted points. -/
theorem resampling_charge {S : Set (Space n)} (hS : MeasurableSet S) :
    (Face.μ n).real S * (1 - (Face.μ n).real S) ≤
      ∑ i, ∫ x in S, 1 - retention S i x ∂Face.μ n := by
  have hm : Measurable (S.indicator (1 : Space n → ℝ)) := measurable_one.indicator hS
  have hL : MemLp (S.indicator (1 : Space n → ℝ)) 2 (Face.μ n) :=
    (memLp_const (1:ℝ)).indicator hS.nullMeasurableSet
  have h := TauCeti.Probability.variance_pi_le_sum_integral_variance
    (fun _ => Face.marginal) hm hL
  rw [ProbabilityTheory.variance_eq_integral hm.aemeasurable] at h
  rw [← indicator_variance hS]
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hi : Integrable (fun x => 1 - retention S i x) (Face.μ n) := by
    refine bound_int (measurable_const.sub (retention_meas hS i)) (C := 1) ?_
    intro x
    obtain ⟨h₀,h₁⟩ := retention_range S i x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [average_line hS i (f := fun x => 1 - retention S i x) (measurable_const.sub (retention_meas hS i)) hi
    (fun x t => by rw [retention_update])]
  apply integral_congr_ae
  filter_upwards with x
  have hl : MeasurableSet (lineSet S i x) := hS.preimage (by fun_prop)
  refine (ProbabilityTheory.variance_eq_integral ?_).trans ?_
  · exact (hm.comp (measurable_update x)).aemeasurable
  · exact indicator_variance hl

end Midpoint
