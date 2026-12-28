/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Midpoint.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Minkowski's integral inequality

For `1 ≤ p` and a jointly a.e. measurable `f : α → β → ℝ≥0∞` on a product of two s-finite measure
spaces,

`(∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν`:

the `Lᵖ(μ)` seminorm of an integral over `ν` is at most the integral over `ν` of the `Lᵖ(μ)`
seminorms. This is the continuous form of Minkowski's inequality
`ENNReal.lintegral_Lp_add_le` for a sum of two functions. A typical use bounds the `Lᵖ` size of a
quantity accumulated along a time interval, such as the length `∫ |γ'|(t) dt` of a random curve,
by the time integral of the `Lᵖ` sizes of the integrand.

The statement is in `ℝ≥0∞`, so it needs no integrability hypotheses.

The proof is by duality. Write `G x = ∫⁻ y, f x y ∂ν` and let `R` be the right-hand side. Hölder's
inequality in `x` for each `y`, followed by Tonelli's theorem, gives
`∫⁻ x, G x * h x ∂μ ≤ R * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q)` for every measurable `h`, where `q` is the
conjugate exponent. When `μ` is finite, testing against `min G n ^ (p - 1)` bounds the integrals
of the truncations `min G n ^ p`, which are finite, and monotone convergence removes the
truncation. An s-finite `μ` is the supremum of finite measures below it, and both sides of the
inequality are monotone in `μ`.

A typical consequence bounds a weighted `Lʳ` norm, over a parameter `t`, of the integrals of `g`
over a family of sets `{x | R t x}`: pulling the power inside makes it an integral of `g` against
the `Lʳ` norms in `t` of the truncated weights (`TauCeti.lintegral_mul_setLIntegral_rpow_le`).
Off-diagonal Marcinkiewicz interpolation uses it with the sets cut out by a height `c * t ^ γ`.

Applied to the counting measure on a countable index type and to the normalised restriction of `μ`
to a set `s`, it says that the `ℓʳ` norm of the averages over `s` of a countable family is at most
the average over `s` of its pointwise `ℓʳ` norm (`TauCeti.tsum_setLAverage_rpow_le`).

## Main declarations

* `TauCeti.lintegral_Lp_lintegral_le`: Minkowski's integral inequality.
* `TauCeti.sum_Lp_lintegral_le`: Minkowski's integral inequality for a finite family, the case of
  the counting measure on a finite set, for an arbitrary measure `μ`.
* `TauCeti.lintegral_mul_setLIntegral_rpow_le`: Minkowski's integral inequality for weighted
  truncations.
* `TauCeti.lintegral_mul_setLIntegral_rpow_le_of_le`: its form for a power weight `t ^ s` on
  `(0, ∞)`, given a bound on each truncation of the weight.
* `TauCeti.lintegral_mul_setLIntegral_ofReal_mul_rpow_lt_le`,
  `TauCeti.lintegral_mul_setLIntegral_le_ofReal_mul_rpow_le`: the two endpoint estimates for the
  truncations of `f` above and up to a height `c * t ^ γ`.
* `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top`: Minkowski's integral inequality for
  the `Lᵖ` seminorm of a Bochner integral, `1 ≤ p < ∞`.
* `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`: the same for `1 ≤ p ≤ ∞`, for integrands
  continuous in the variable of the `Lᵖ` norm.
* `TauCeti.tsum_setLAverage_rpow_le`: Minkowski's inequality for the averages of a countable
  family.

* `TauCeti.abs_integral_pair_rpow_le_of_ae_le`:
  two-coordinate Minkowski for Bochner integrals.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Theorem 6.19.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Set Function
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- The duality bound behind Minkowski's integral inequality: by Hölder's inequality in `x` for
each `y` and Tonelli's theorem, pairing `x ↦ ∫⁻ y, f x y ∂ν` with `h` costs at most the right-hand
side of Minkowski's inequality times the `L^q` seminorm of `h`. -/
private lemma lintegral_lintegral_mul_le [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : Measurable (uncurry f)) {h : α → ℝ≥0∞} (hh : Measurable h) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    ∫⁻ x, (∫⁻ y, f x y ∂ν) * h x ∂μ ≤
      (∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν) * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) := by
  calc ∫⁻ x, (∫⁻ y, f x y ∂ν) * h x ∂μ = ∫⁻ x, ∫⁻ y, f x y * h x ∂ν ∂μ :=
        lintegral_congr fun x ↦ (lintegral_mul_const _ (hf.comp measurable_prodMk_left)).symm
    _ = ∫⁻ y, ∫⁻ x, f x y * h x ∂μ ∂ν :=
        lintegral_lintegral_swap (hf.mul (hh.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) ∂ν :=
        lintegral_mono fun y ↦ ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
          (hf.comp measurable_prodMk_right).aemeasurable hh.aemeasurable
    _ = _ := lintegral_mul_const _ (((hf.pow_const p).lintegral_prod_left' (μ := μ)).pow_const _)

/-- Minkowski's integral inequality for a jointly measurable integrand, a finite measure `μ` and
`1 < p`. Testing the duality bound against `min (∫⁻ y, f x y ∂ν) n ^ (p - 1)` bounds the integrals
of the truncations `min (∫⁻ y, f x y ∂ν) n ^ p`, which are finite, and monotone convergence removes
the truncation. -/
private lemma lintegral_Lp_lintegral_le_of_isFiniteMeasure [IsFiniteMeasure μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : 1 < p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  set R := ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν
  set G : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, f x y ∂ν
  have hG : Measurable G := hf.lintegral_prod_right' (ν := ν)
  have hp0 : 0 < p := one_pos.trans hp
  have hpq : p.HolderConjugate p.conjExponent := .conjExponent hp
  have hT (n : ℕ) : Measurable fun x ↦ min (G x) n := hG.min measurable_const
  have hN (n : ℕ) : ∫⁻ x, min (G x) n ^ p ∂μ ≤ R ^ p := by
    set N := ∫⁻ x, min (G x) n ^ p ∂μ
    have hfin : N ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (min_le_right (G x) n) hp0.le)
      simpa [lintegral_const] using
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
          (measure_ne_top μ univ)
    have h1 : N ≤ R * N ^ (1 / p.conjExponent) := by
      calc N ≤ ∫⁻ x, G x * min (G x) n ^ (p - 1) ∂μ := lintegral_mono fun x ↦ by
            calc min (G x) n ^ p = min (G x) n * min (G x) n ^ (p - 1) := by
                  conv_lhs => rw [← add_sub_cancel 1 p, ENNReal.rpow_add_of_nonneg _ _ zero_le_one
                    (sub_nonneg.2 hp.le), ENNReal.rpow_one]
              _ ≤ _ := by gcongr; exact min_le_left _ _
        _ ≤ R * (∫⁻ x, (min (G x) n ^ (p - 1)) ^ p.conjExponent ∂μ) ^ (1 / p.conjExponent) :=
            lintegral_lintegral_mul_le hf ((hT n).pow_const _) hpq
        _ = _ := by simp_rw [← ENNReal.rpow_mul, hpq.sub_one_mul_conj, N]
    -- `N ≤ R * N ^ (1 / q)` with `N` finite gives `N ^ (1 / p) ≤ R`.
    rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
    rcases eq_or_ne N 0 with hN0 | hN0
    · simp [hN0, hp0]
    have hsplit : N ^ (1 / p) * N ^ (1 / p.conjExponent) = N := by
      rw [← ENNReal.rpow_add _ _ hN0 hfin, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.2 hN0) hfin).ne'
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hpq.symm.pos).le hfin)).1 (hsplit.trans_le h1)
  have hsup (x : α) : G x ^ p = ⨆ n : ℕ, min (G x) n ^ p := by
    rw [← ENNReal.iSup_rpow_of_pos hp0, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, lintegral_congr hsup,
    lintegral_iSup (fun n ↦ (hT n).pow_const p) fun n m hnm x ↦ by dsimp only; gcongr]
  exact iSup_le hN

/-- Minkowski's integral inequality for a jointly measurable integrand. An s-finite measure `μ` is
the supremum of finite measures below it, so the bound follows from the finite case. -/
private lemma lintegral_Lp_lintegral_le_of_measurable [SFinite μ] [SFinite ν]
    {f : α → β → ℝ≥0∞} (hf : Measurable (uncurry f)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with rfl | hp1
  · simpa using (lintegral_lintegral_swap hf.aemeasurable).le
  have hp0 : 0 < p := one_pos.trans hp1
  -- The finite partial sums `m s` of a sequence of finite measures adding up to `μ`.
  set m : Finset ℕ → Measure α := fun s ↦ ∑ i ∈ s, sfiniteSeq μ i
  have hμ (g : α → ℝ≥0∞) : ∫⁻ x, g x ∂μ = ⨆ s, ∫⁻ x, g x ∂m s := by
    conv_lhs => rw [← sum_sfiniteSeq μ, lintegral_sum_measure, tsum_eq_iSup_sum]
    simp_rw [m, lintegral_finsetSum_measure]
  have hm (s : Finset ℕ) (g : α → ℝ≥0∞) : ∫⁻ x, g x ∂m s ≤ ∫⁻ x, g x ∂μ :=
    hμ g ▸ le_iSup (fun s ↦ ∫⁻ x, g x ∂m s) s
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, hμ]
  refine iSup_le fun s ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hp0, ← one_div]
  exact (lintegral_Lp_lintegral_le_of_isFiniteMeasure hf hp1).trans
    (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hm s _) (one_div_pos.2 hp0).le)

/-- **Minkowski's integral inequality.** For `1 ≤ p` and a jointly a.e. measurable
`f : α → β → ℝ≥0∞`, the `Lᵖ(μ)` seminorm of `x ↦ ∫⁻ y, f x y ∂ν` is at most the integral over `ν`
of the `Lᵖ(μ)` seminorms of the functions `x ↦ f x y`:
`(∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν`. -/
theorem lintegral_Lp_lintegral_le [SFinite μ] [SFinite ν] {f : α → β → ℝ≥0∞}
    (hf : AEMeasurable (uncurry f) (μ.prod ν)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, f x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, f x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  set g : α → β → ℝ≥0∞ := curry (hf.mk _)
  have hg : Measurable (uncurry g) := by simpa [g] using hf.measurable_mk
  have hfg : ∀ᵐ z ∂μ.prod ν, uncurry f z = uncurry g z := by
    filter_upwards [hf.ae_eq_mk] with z hz
    simpa [g] using hz
  -- Replace `f` by its measurable modification `g` on both sides.
  have hL : ∀ᵐ x ∂μ, ∫⁻ y, f x y ∂ν = ∫⁻ y, g x y ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx using lintegral_congr_ae hx
  have hR : ∀ᵐ y ∂ν, ∫⁻ x, f x y ^ p ∂μ = ∫⁻ x, g x y ^ p ∂μ := by
    have hswap : ∀ᵐ z ∂ν.prod μ, uncurry f z.swap = uncurry g z.swap :=
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hfg
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact lintegral_congr_ae (hy.mono fun x hx ↦ by simpa using congrArg (· ^ p) hx)
  rw [lintegral_congr_ae (hL.mono fun x hx ↦ by rw [hx]),
    lintegral_congr_ae (hR.mono fun y hy ↦ by rw [hy])]
  exact lintegral_Lp_lintegral_le_of_measurable hg hp

/-- **Minkowski's integral inequality for Bochner integrals.** Let `1 ≤ p < ∞` and let
`F : α → β → E` be jointly a.e. strongly measurable. Then the `Lᵖ(μ)` seminorm of
`x ↦ ∫ y, F x y ∂ν` is at most the integral over `ν` of the `Lᵖ(μ)` seminorms of the functions
`x ↦ F x y`. For `p = ∞` see `TauCeti.eLpNorm_integral_le_lintegral_eLpNorm`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SFinite μ] [SFinite ν] {F : α → β → E}
    (hF : AEStronglyMeasurable (uncurry F) (μ.prod ν)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (fun x ↦ ∫ y, F x y ∂ν) p μ ≤ ∫⁻ y, eLpNorm (fun x ↦ F x y) p μ ∂ν := by
  have hint : AEStronglyMeasurable (fun x ↦ ∫ y, F x y ∂ν) μ := hF.integral_prod_right'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hint]
  calc (∫⁻ x, ‖∫ y, F x y ∂ν‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ y, ‖F x y‖ₑ ∂ν) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
        gcongr with x
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, (∫⁻ x, ‖F x y‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ∂ν :=
        lintegral_Lp_lintegral_le (f := fun x y ↦ ‖F x y‖ₑ) hF.eNorm hp1
    _ ≤ _ := by
        refine lintegral_mono fun y ↦ ?_
        by_cases hy : AEStronglyMeasurable (fun x ↦ F x y) μ
        · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hy]
        · rw [eLpNorm_of_not_aestronglyMeasurable hy]
          exact le_top

end TauCeti
