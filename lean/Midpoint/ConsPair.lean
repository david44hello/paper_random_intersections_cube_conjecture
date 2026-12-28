-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

def extendPair {n : ℕ} (a : ℝ × ℝ) (p : Space n × Space n) :
    Space (n+1) × Space (n+1) :=
  (Fin.cons a.1 p.1, Fin.cons a.2 p.2)

private lemma pair_shuffle_measurePreserving {n : ℕ}
    {μ : Measure ℝ} {ν : Measure (Space n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving
      (fun q : (ℝ × ℝ) × (Space n × Space n) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ.prod μ).prod (ν.prod ν))
      ((μ.prod ν).prod (μ.prod ν)) := by
  have hμ : MeasurePreserving (id : ℝ → ℝ) μ μ := ⟨measurable_id, by simp⟩
  have hν : MeasurePreserving (id : Space n → Space n) ν ν := ⟨measurable_id, by simp⟩
  have h₁ := measurePreserving_prodAssoc μ μ (ν.prod ν)
  have h₂ := hμ.prod (measurePreserving_prodAssoc μ ν ν).symm
  have h₃ := hμ.prod ((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod hν)
  have h₄ := hμ.prod (measurePreserving_prodAssoc ν μ ν)
  have h₅ := (measurePreserving_prodAssoc μ ν (μ.prod ν)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private lemma cons_measurePreserving {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    MeasurePreserving
      (fun q : ℝ × Space n => Fin.cons q.1 q.2)
      (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n+1) => μ) := by
  have he : (fun q : ℝ × Space n => (Fin.cons q.1 q.2 : Space (n+1))) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    funext q
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [he]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm

private lemma extendPair_measurePreserving {n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    MeasurePreserving
      (fun q : (ℝ × ℝ) × (Space n × Space n) => extendPair q.1 q.2)
      ((μ.prod μ).prod
        ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ)))
      ((Measure.pi fun _ : Fin (n+1) => μ).prod
        (Measure.pi fun _ : Fin (n+1) => μ)) := by
  have hc := cons_measurePreserving (n := n) (μ := μ)
  exact (hc.prod hc).comp
    (pair_shuffle_measurePreserving
      (n := n) (μ := μ) (ν := Measure.pi fun _ : Fin n => μ))

theorem cons_pair_integral {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : Space (n+1) × Space (n+1) → ℝ} (hf : Measurable f) (hb : ∀ p, |f p| ≤ 1) :
    (∫ p, f p ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) =
      ∫ p : Space n × Space n, ∫ a : ℝ × ℝ, f (extendPair a p) ∂μ.prod μ
        ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ) := by
  have hmp := extendPair_measurePreserving (n := n) (μ := μ)
  have hg :
      Integrable
        (fun q : (ℝ × ℝ) × (Space n × Space n) => f (extendPair q.1 q.2))
        ((μ.prod μ).prod
          ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => μ))) := by
    refine (integrable_const (1 : ℝ)).mono'
      (hf.comp hmp.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => by
      simpa [Real.norm_eq_abs] using hb (extendPair q.1 q.2)
  calc
    (∫ p, f p ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) =
        ∫ q : (ℝ × ℝ) × (Space n × Space n),
          f (extendPair q.1 q.2)
          ∂(μ.prod μ).prod
            ((Measure.pi fun _ : Fin n => μ).prod
              (Measure.pi fun _ : Fin n => μ)) := by
      rw [← hmp.map_eq]
      exact integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable
    _ = ∫ p : Space n × Space n, ∫ a : ℝ × ℝ,
          f (extendPair a p) ∂μ.prod μ
          ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ) :=
      integral_prod_symm _ hg

end Midpoint
