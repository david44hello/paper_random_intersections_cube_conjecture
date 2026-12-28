-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairLaw
public import Midpoint.External.TauCeti.Probability.Concentration.EfronStein

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint

theorem variance_mix {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : α → β → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ x y, |f x y| ≤ 1) :
    variance μ (fun x => ∫ y, f x y ∂ν) ≤ ∫ y, variance μ (fun x => f x y) ∂ν := by
  have hi : Integrable (Function.uncurry f) (μ.prod ν) :=
    bound_int hf fun p => hb p.1 p.2
  let m := fun y => ∫ x, f x y ∂μ
  have hm : Measurable m := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hm1 : ∀ y, |m y| ≤ 1 := by
    intro y
    simpa [m] using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x y)
      (C := 1) (ae_of_all _ fun x => by simpa using hb x y)
  have h₂ (x : α) (y : β) : |f x y - m y| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (hb x y) (hm1 y)).trans (by norm_num))
  let g := fun x y => (f x y - m y)^2
  have hgi : Integrable (Function.uncurry g) (μ.prod ν) := by
    refine bound_int ((hf.sub (hm.comp measurable_snd)).pow_const 2) (C := 2^2) ?_
    intro p
    change |(f p.1 p.2 - m p.2)^2| ≤ _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h₂ _ _) _
  unfold variance
  rw [integral_integral_swap hi]
  refine le_trans ?_ (integral_integral_swap hgi).le
  apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) hgi.integral_prod_left
  filter_upwards with x
  have hx : Measurable (f x) := hf.comp (measurable_prodMk_left (x := x))
  have hl : MemLp (fun y => f x y - m y) 2 ν :=
    MemLp.of_bound (hx.sub hm).aestronglyMeasurable 2
      (ae_of_all _ fun y => by simpa using h₂ x y)
  have hv' := ProbabilityTheory.variance_nonneg (fun y => f x y - m y) ν
  rw [ProbabilityTheory.variance_eq_sub hl,integral_sub (bound_int hx (hb x))
    (bound_int hm hm1)] at hv'
  exact sub_nonneg.mp hv'

theorem variance_product {n : ℕ} {f : Space n → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    variance (centers n) f ≤ ∑ i, ∫ s, variance triangular
      (fun t => f (Function.update s i t)) ∂centers n := by
  have hl : MemLp f 2 (Measure.pi fun _ => triangular) :=
    MemLp.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hb x)
  have h := TauCeti.Probability.variance_pi_le_sum_integral_variance
    (fun _ => triangular) hf hl
  rw [ProbabilityTheory.variance_eq_integral hf.aemeasurable] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => integral_congr_ae ?_)
  filter_upwards with s
  exact ProbabilityTheory.variance_eq_integral (hf.comp (measurable_update s)).aemeasurable

end Midpoint
