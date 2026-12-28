-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

private theorem pair_kernel_mul_integrable {α : Type} [MeasurableSpace α]
    {ν : Measure (α × α)} {f : α × α → ℝ} (hf : Integrable f ν)
    {S : α → α → ℝ} (hS : Measurable (Function.uncurry S))
    (hs : ∀ x y, |S x y| ≤ 1) :
    Integrable (fun z : α × α => S z.1 z.2 * f z) ν := by
  refine hf.bdd_mul (c := 1) hS.aestronglyMeasurable ?_
  filter_upwards with z
  change ‖S z.1 z.2‖ ≤ 1
  rw [Real.norm_eq_abs]
  exact hs z.1 z.2

/-- Pairing the row integral of a bounded antisymmetric kernel with `g`
is bounded by half the expected absolute pairwise difference of `g`. -/
theorem centered_pair_bound_exact {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (hg : Integrable g μ)
    (S : α → α → ℝ) (hS : Measurable (Function.uncurry S))
    (ha : ∀ x y, S x y = -S y x) (hs : ∀ x y, |S x y| ≤ 1) :
    (∫ x, (∫ y, S x y ∂μ) * g x ∂μ) ≤
      (∫ z, |g z.1 - g z.2| ∂μ.prod μ) / 2 := by
  have hg₁ : Integrable (fun z : α × α => g z.1) (μ.prod μ) :=
    hg.comp_fst μ
  have hg₂ : Integrable (fun z : α × α => g z.2) (μ.prod μ) :=
    hg.comp_snd μ
  have h₁ : Integrable (fun z : α × α => S z.1 z.2 * g z.1) (μ.prod μ) :=
    pair_kernel_mul_integrable hg₁ hS hs
  have h₂ : Integrable (fun z : α × α => S z.1 z.2 * g z.2) (μ.prod μ) :=
    pair_kernel_mul_integrable hg₂ hS hs
  have hfub : (∫ z, S z.1 z.2 * g z.1 ∂μ.prod μ) =
      ∫ x, (∫ y, S x y ∂μ) * g x ∂μ := by
    simp_rw [← integral_mul_const]
    exact integral_prod _ h₁
  have hswap : (∫ z, S z.1 z.2 * g z.2 ∂μ.prod μ) =
      -(∫ z, S z.1 z.2 * g z.1 ∂μ.prod μ) := by
    rw [integral_prod_symm _ h₂, integral_prod _ h₁, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    change (∫ y, S y x * g x ∂μ) = -(∫ y, S x y * g x ∂μ)
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    change S y x * g x = -(S x y * g x)
    rw [ha y x, neg_mul]
  have hbound :
      (∫ z, S z.1 z.2 * g z.1 - S z.1 z.2 * g z.2 ∂μ.prod μ) ≤
        ∫ z, |g z.1 - g z.2| ∂μ.prod μ := by
    refine integral_mono (h₁.sub h₂) (hg₁.sub hg₂).abs fun z => ?_
    change S z.1 z.2 * g z.1 - S z.1 z.2 * g z.2 ≤ |g z.1 - g z.2|
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs z.1 z.2)
  rw [integral_sub h₁ h₂, hswap, hfub, sub_neg_eq_add, ← mul_two] at hbound
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hbound

/-- The antisymmetric pairing estimate with an almost everywhere uniform
error in the row integral of the kernel. -/
theorem centered_pair_bound {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g T : α → ℝ} (hg : Integrable g μ) (hT : Measurable T) (hb : ∀ᵐ x ∂μ, |T x| ≤ 1)
    (S : α → α → ℝ) (hS : Measurable (Function.uncurry S))
    (ha : ∀ x y, S x y = -S y x) (hs : ∀ x y, |S x y| ≤ 1)
    {ε : ℝ} (he : 0 ≤ ε) (herr : ∀ᵐ x ∂μ, |T x - ∫ y, S x y ∂μ| ≤ ε) :
    (∫ x, T x * g x ∂μ) ≤ (∫ z, |g z.1 - g z.2| ∂μ.prod μ)/2 + ε * ∫ x, |g x| ∂μ := by
  have hTg : Integrable (fun x => T x * g x) μ := by
    refine hg.bdd_mul (c := 1) hT.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hb
  have hSg : Integrable (fun x => (∫ y, S x y ∂μ) * g x) μ := by
    have hi : Integrable (fun z : α × α => S z.1 z.2 * g z.1) (μ.prod μ) :=
      pair_kernel_mul_integrable (hg.comp_fst μ) hS hs
    simp_rw [← integral_mul_const]
    exact hi.integral_prod_left
  calc
    (∫ x, T x * g x ∂μ) ≤
        ∫ x, (∫ y, S x y ∂μ) * g x + ε * |g x| ∂μ := by
      refine integral_mono_ae hTg (hSg.add (hg.abs.const_mul ε)) ?_
      filter_upwards [herr] with x hx
      change T x * g x ≤ (∫ y, S x y ∂μ) * g x + ε * |g x|
      rw [← sub_le_iff_le_add', ← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul hx le_rfl (abs_nonneg _) he
    _ = (∫ x, (∫ y, S x y ∂μ) * g x ∂μ) + ε * ∫ x, |g x| ∂μ := by
      rw [integral_add hSg (hg.abs.const_mul ε), integral_const_mul]
    _ ≤ (∫ z, |g z.1 - g z.2| ∂μ.prod μ)/2 + ε * ∫ x, |g x| ∂μ :=
      add_le_add (centered_pair_bound_exact μ hg S hS ha hs) le_rfl

end Midpoint
