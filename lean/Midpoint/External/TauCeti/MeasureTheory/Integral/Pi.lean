/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Marginal
import Midpoint.External.TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Integrals over finite product measures

This file collects integration results for finite product measures. In addition to the lower
integral product formula, it gives a Fubini identity obtained by refreshing two coordinates with
independent samples.

The `ℝ≥0∞`-valued companion of Mathlib's `MeasureTheory.integral_fintype_prod_eq_prod`: over
`MeasureTheory.Measure.pi`, the lower integral of a product `∏ i, f i (x i)` of functions each
depending on a single coordinate is the product of the one-dimensional lower integrals.
For arbitrary `ℝ≥0`-valued coordinate factors,
`TauCeti.lintegral_fintype_prod_le_prod` gives the upper bound without measurability.
`TauCeti.lintegral_pi_prod_reindex` transports the product lower integral along an
index equivalence, and `TauCeti.lintegral_pi_prod_succ` splits off coordinate zero
as a binary product lower integral.

Mathlib proves the Bochner version (and the matching integrability statements) but not this one,
even though the `ℝ≥0∞` version needs no integrability hypothesis at all, since every factor is
automatically "integrable" in the lower-integral sense. The proof is the same induction as
Mathlib's: reduce a `Fin (n + 1)`-indexed product to a binary product measure along
`MeasureTheory.measurePreserving_piFinSuccAbove`, split it with
`MeasureTheory.lintegral_prod_mul`, and transfer an arbitrary `Fintype` index to `Fin` along
`MeasureTheory.measurePreserving_piCongrLeft`.

The coordinate replacement bounds use `TauCeti.measurePreserving_piSplitAt` to isolate one
coordinate at a time before applying Fubini. For finite products of probability measures,
summing these bounds controls the difference of the product integrals.

## Main statements

* `TauCeti.lintegral_fintype_prod_eq_prod`: the product formula, for measurable factors.
* `TauCeti.lintegral_fintype_prod_eq_prod₀`: the same for almost everywhere measurable factors.
* `TauCeti.lintegral_pi_update`: refreshing a coordinate preserves lower integrals.
* `TauCeti.ae_memLp_pi_update`: almost every refreshed coordinate slice is in `Lᵖ`.
* `TauCeti.integral_pi_eq_integral_integral_update`: the two-coordinate Fubini
  identity.
* `TauCeti.integral_pi_succ`: splitting off the zeroth coordinate of a finite product measure.
* `TauCeti.integrable_pi_succ`: the integrability counterpart of `TauCeti.integral_pi_succ`.
* `TauCeti.integral_pi_fin_succ_eq_integral_integral_finCons`: the iterated form
  of `TauCeti.integral_pi_succ`, with `Fin.cons` in place of the equivalence.
* `TauCeti.integral_integral_update_pi`: the one-coordinate Fubini identity.
* `TauCeti.integrable_comp_update_prod`, `TauCeti.ae_integrable_comp_update`,
  `TauCeti.ae_forall_integrable_comp_update_eval`, `TauCeti.integrable_integral_update`,
  `TauCeti.integral_integral_update_pi_swap`: for an integrable function and a finite refreshed
  factor, the refresh pullback and almost every section through one coordinate are integrable, and
  so is the partial integral over the other coordinates, whose integral is that of the function
  times the mass of the refreshed factor (the last is `TauCeti.integral_integral_update_pi` with
  the two integrals in the opposite order).
* `TauCeti.integral_mul_comp_eval_eq`: Fubini for a function times a function of one coordinate,
  integrated against the partial integrals over the other coordinates.
* `TauCeti.integral_comp_eval_mul_comp_eval`: functions of two distinct coordinates factorise,
  up to the product of the masses of the other factors.
* `TauCeti.integral_pi_sum_mul`: Fubini over a sum of index types, for a product of a function of
  each block of coordinates.
* `TauCeti.setIntegral_prod_le_exp_mul_pow`: the exponential-moment (Chernoff) bound for the
  integral of `∏ i, g (x i)` over the half-space `∑ i, x i ≤ s`, by the `card ι`-th power of the
  one-dimensional integral of `exp (-(l * x)) * g x`.
* `TauCeti.norm_integral_pi_sub_integral_pi_le_of_eq_off` and
  `TauCeti.norm_integral_pi_sub_integral_pi_le_of_ae_slice_le`: bounds for replacing one coordinate
  or all coordinates of a product measure.
* `TauCeti.integral_pi_comp_perm`: a function invariant under a permutation of the coordinates
  has the same integral under the product measure and under the product of the permuted factors.
* `TauCeti.ae_slice_pi_eq_zero`: for a binary kernel whose second-variable slices are a.e.
  integrable with integral zero, fixing one coordinate and integrating another against
  `Measure.pi μ` yields an a.e. integrable function with integral zero.
-/

public section

open Function _root_.MeasureTheory _root_.MeasureTheory.Measure

open scoped ENNReal NNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)]

/-- Refreshing one coordinate with an independent sample preserves the lower integral over a
finite product of probability measures. -/
theorem lintegral_pi_update (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : (∀ i, α i) → ℝ≥0∞} (hg : Measurable g) (i : ι) :
    (∫⁻ x, ∫⁻ y, g (Function.update x i y) ∂μ i ∂Measure.pi μ) =
      ∫⁻ x, g x ∂Measure.pi μ := by
  have hm : Measurable (fun q : (∀ j, α j) × α i ↦ g (Function.update q.1 i q.2)) :=
    hg.comp measurable_update'
  apply lintegral_eq_of_lmarginal_eq (μ := μ) {i} hm.lintegral_prod_right hg
  simp only [lmarginal_singleton]
  funext x
  simp only [Function.update_idem]
  simp

end TauCeti
