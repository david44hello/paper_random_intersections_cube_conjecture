-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Triangle
public import Midpoint.FaceWeights
public import Midpoint.External.TauCeti.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ}

def centers (n : ℕ) : Measure (Space n) := Measure.pi fun _ => triangular
instance : IsProbabilityMeasure (centers n) := by unfold centers; infer_instance

def cubePair (p : Space n × Space n) : Space n × Space n :=
  (p.1 + offset p.1 p.2,p.1 - offset p.1 p.2)

@[fun_prop] theorem cubePair_cont : Continuous (cubePair (n := n)) := by
  unfold cubePair offset
  fun_prop

theorem cubePair_preserving (n : ℕ) :
    MeasurePreserving cubePair ((centers n).prod (Face.μ n)) ((Face.μ n).prod (Face.μ n)) := by
  have h : MeasurePreserving (fun p : Fin n → ℝ × ℝ => fun i => endpointPair (p i))
      (Measure.pi fun _ => triangular.prod Face.marginal)
      (Measure.pi fun _ => Face.marginal.prod Face.marginal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.pi_map_pi (f := fun _ => endpointPair)
      (fun _ => endpointPair_cont.measurable.aemeasurable)]
    simp_rw [endpointPair_preserving.map_eq]
  have e := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => triangular) (fun _ => Face.marginal)).symm
  have d := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => Face.marginal) (fun _ => Face.marginal)
  exact d.comp (h.comp e)

theorem midLaw_cube (n : ℕ) : midLaw (cube n) = centers n := by
  have he : mid ∘ cubePair (n := n) = Prod.fst := by
    ext p i
    simp [mid,cubePair]
    ring
  rw [midLaw,uniform_cube_eq,← (cubePair_preserving n).map_eq,
    Measure.map_map mid_continuous.measurable cubePair_cont.measurable,he]
  exact measurePreserving_fst.map_eq

theorem refresh_preserving {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Fin n) :
    MeasurePreserving (fun p : Space n × ℝ => Function.update p.1 i p.2)
      ((Measure.pi fun _ => μ).prod μ) (Measure.pi fun _ => μ) := by
  refine ⟨measurable_update',Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf measurable_update',lintegral_prod _ (by exact (hf.comp measurable_update').aemeasurable)]
  exact TauCeti.lintegral_pi_update (fun _ => μ) hf i

theorem transfer {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p : α → β} (hp : MeasurePreserving p μ ν)
    {f : β → ℝ} (hf : Measurable f) : (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem refresh_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] (i : Fin n)
    {f : Space n → ℝ} (hf : Measurable f) (hi : Integrable f (Measure.pi fun _ => μ)) :
    (∫ x, ∫ t, f (Function.update x i t) ∂μ ∂Measure.pi fun _ => μ) =
      ∫ x, f x ∂Measure.pi fun _ => μ := by
  have h := refresh_preserving (μ := μ) i
  exact (integral_prod _ ((h.integrable_comp hf.aestronglyMeasurable).2 hi)).symm.trans
    (transfer h hf)

theorem center_ae : ∀ᵐ s ∂centers n, ∀ i, |s i| < 1 := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae (μ := fun _ => triangular) (i := i) triangular_ae

theorem cube_endpoints {s z : Space n} (hs : ∀ i, |s i| < 1) (hz : z ∈ cube n) :
    s + offset s z ∈ cube n ∧ s - offset s z ∈ cube n := by
  have h := fun i => (endpointPair_iff (s := s i) (z := z i) (hs i)).mpr ⟨hz.1 i,hz.2 i⟩
  exact ⟨⟨fun i => (h i).1.1,fun i => (h i).1.2⟩,fun i => (h i).2.1,fun i => (h i).2.2⟩

end Midpoint
