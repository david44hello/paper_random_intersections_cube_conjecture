-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.EvenContraction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem variance_affine_half {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hi : Integrable f μ) :
    variance μ (fun x => (1+f x)/2) = variance μ f / 4 := by
  rw [variance,variance,integral_div (f := fun x => 1+f x),
    integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem signed_contraction {n : ℕ} {f : Density n} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hs : SignTest f) :
    variance (centers n) (midpointAverage f) ≤ 2/5 * variance (Face.μ n) f := by
  let g := fun x => (1+f x)/2
  have hg : UnitTest g := by
    refine ⟨(measurable_const.add hf).div_const _, ?_, ?_⟩ <;> intro x <;> unfold g <;>
      linarith [abs_le.mp (hb x)]
  have he : SignTest g := by
    intro x y h
    unfold g; rw [hs x y h]
  have h := even_contraction hg he
  have hm : Measurable (fun p : Space n × Space n => f (p.1 + offset p.1 p.2)) :=
    hf.comp (by unfold offset; fun_prop)
  have hi : Integrable (midpointAverage f) (centers n) :=
    (bound_int (μ := (centers n).prod (Face.μ n)) hm (C := 1) (fun _ => hb _)).integral_prod_left
  have hx : midpointAverage g = fun s => (1+midpointAverage f s)/2 := by
    ext s
    have hj : Integrable (fun z => f (s+offset s z)) (Face.μ n) :=
      bound_int (hm.comp measurable_prodMk_left) (C := 1) (fun _ => hb _)
    rw [midpointAverage]
    unfold g
    rw [integral_div,integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
    rfl
  rw [hx,variance_affine_half hi] at h
  unfold g at h
  rw [variance_affine_half (bound_int hf hb)] at h
  linarith

end Midpoint
