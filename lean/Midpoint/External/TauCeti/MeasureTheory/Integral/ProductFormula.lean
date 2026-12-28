/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Constructions.Pi

/- Extracted from MeasureTheory/Integral/Pi.lean, with the Fin n lemma made public. -/
public section
open MeasureTheory Measure
open scoped ENNReal
namespace TauCeti

/-- For a `Fin (n + 1)` family of σ-finite measures, split the lower integral of a
coordinatewise product into a lower integral over the binary product of `μ 0` and the
remaining product measure. The factors `f i` need not be measurable. -/
theorem lintegral_pi_prod_succ {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ =
      ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
        ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
  (lintegral_congr fun x : ∀ i, α i => Fin.prod_univ_succAbove (fun i => f i (x i)) 0).trans
    ((measurePreserving_piFinSuccAbove μ 0).lintegral_map_equiv
      (fun z => f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j))
      (MeasurableEquiv.piFinSuccAbove α 0)).symm

theorem lintegral_fin_nat_prod_eq_prod {n : ℕ} {α : Fin n → Type*}
    {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)} [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprodm : Measurable fun z : ∀ j : Fin n, α ((0 : Fin (n + 1)).succAbove j) =>
          ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j) :=
        Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
      calc ∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ
          = ∫⁻ z, f 0 z.1 * ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z.2 j)
              ∂(μ 0).prod (Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j)) :=
            lintegral_pi_prod_succ
        _ = (∫⁻ y, f 0 y ∂μ 0)
              * ∫⁻ z, ∏ j, f ((0 : Fin (n + 1)).succAbove j) (z j)
                  ∂Measure.pi fun j => μ ((0 : Fin (n + 1)).succAbove j) :=
            lintegral_prod_mul (hf 0).aemeasurable hprodm.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j, ∫⁻ y, f ((0 : Fin (n + 1)).succAbove j) y
              ∂μ ((0 : Fin (n + 1)).succAbove j) := by rw [ih fun j => hf _]
        _ = ∏ i, ∫⁻ y, f i y ∂μ i :=
            (Fin.prod_univ_succAbove (fun i => ∫⁻ y, f i y ∂μ i) 0).symm


end TauCeti
