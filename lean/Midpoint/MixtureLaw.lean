-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FarYield

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {b c : α → ℝ} {q : ℝ → α → ℝ} {δ ε κ : ℝ}

def nearSet (b c : α → ℝ) (δ : ℝ) :=
  {z | 1-δ ≤ b z ∧ 1-δ ≤ c z}

def rawLoss (μ : Measure α) (b : α → ℝ) := ∫ z, 1-b z ∂μ

structure MixLaw (μ : Measure α) (b c : α → ℝ) (q : ℝ → α → ℝ) : Prop where
  left : UnitTest b
  right : UnitTest c
  test : UnitTest (Function.uncurry q)
  law : ∀ᵐ z ∂μ, ∀ t : ℝ, |t| < 1 → q t z = pairProb (b z) (c z) t

structure MixSizes (δ ε κ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/4
  eps : 0 < ε
  eps' : ε ≤ 1/10
  kap : 0 < κ
  tiny : κ ≤ ε*δ/100

structure Reliable (μ : Measure α) (b c : α → ℝ) (κ : ℝ) : Prop where
  left : rawLoss μ b ≤ κ
  right : rawLoss μ c ≤ κ

omit [IsProbabilityMeasure μ] in
theorem MixLaw.near_meas (h : MixLaw μ b c q) (δ : ℝ) :
    MeasurableSet (nearSet b c δ) :=
  (measurableSet_le measurable_const h.left.meas).inter
    (measurableSet_le measurable_const h.right.meas)

omit [IsProbabilityMeasure μ] in
theorem MixLaw.average (h : MixLaw μ b c q) :
    ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = b z * c z := by
  filter_upwards [h.law] with z hz
  exact (integral_congr_ae (triangular_ae.mono hz)).trans
    (pair_mean ⟨h.left.lo _,h.left.hi _⟩ ⟨h.right.lo _,h.right.hi _⟩)

theorem pairProb_lower {x y t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ht : |t| < 1) : (1-|t|)*(1-pairProb x y t) ≤ (1-x)+(1-y) := by
  have hp := sub_pos.mpr ht
  have h : 2*(1-|t|) - 2*((1-x)+(1-y)) ≤ upperEnd t x y - lowerEnd t x y := by
    rcases le_total x y with h|h
    · rw [width_formula h]
      exact le_min (by linarith [abs_nonneg t,hy.2]) (by linarith [hx.2,hy.2])
    rw [width_swap,width_formula h]
    exact le_min (by linarith [abs_nonneg t,hx.2]) (by linarith [hx.2,hy.2])
  rw [pairProb,pairTest_measure ht hx.2 hy.2,mul_sub,mul_one,
    show ∀ u : ℝ, (1-|t|)*(u/(2*(1-|t|))) = u/2 by intro; field_simp]
  linarith [le_max_left (upperEnd t x y - lowerEnd t x y) (0:ℝ)]

theorem loss_to_log {r : ℝ} (h : MixSizes δ ε κ)
    (hr : δ*(1-r) ≤ 4*κ) :
    99/100 ≤ r ∧ -ε/2 ≤ Real.log r := by
  have hl : 1-r ≤ ε/25 := (mul_le_mul_iff_right₀ h.pos).mp (by linarith [h.tiny])
  have h₁ : 99/100 ≤ r := by linarith [h.eps']
  have hp : 0 < r := by linarith
  have ht := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at ht
  have hi : r⁻¹ ≤ 1+ε/2 := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left h₁ h.eps.le,h.eps]
  exact ⟨h₁,by linarith⟩

theorem Reliable.project {u : α → ℝ} (h : Reliable μ b c κ) (h₁ : UnitTest b)
    (h₂ : UnitTest c) (hu : UnitTest u)
    (hp : ∀ᵐ z ∂μ, δ*(1-u z) ≤ 2*((1-b z)+(1-c z))) :
    δ*(1-∫ z, u z ∂μ) ≤ 4*κ := by
  have hh : (∫ z, δ*(1-u z) ∂μ) ≤ ∫ z, 2*((1-b z)+(1-c z)) ∂μ :=
    integral_mono_ae (hu.compl.int.const_mul _)
      ((h₁.compl.int.add h₂.compl.int).const_mul _) hp
  rw [integral_const_mul,integral_const_mul,integral_add h₁.compl.int h₂.compl.int,
    integral_sub (integrable_const _) hu.int,integral_const,probReal_univ,one_smul] at hh
  have ha := h.left
  have hb := h.right
  unfold rawLoss at ha hb
  linarith only [hh,ha,hb]

theorem Reliable.near_mass (hr : Reliable μ b c κ) (h : MixLaw μ b c q)
    (hs : MixSizes δ ε κ) :
    let D := ∫ z, (nearSet b c δ).indicator (fun z => b z*c z) z ∂μ
    99/100 ≤ D ∧ -ε/2 ≤ Real.log D := by
  apply loss_to_log hs
  apply hr.project h.left h.right ((h.left.mul h.right).mask (h.near_meas _))
  filter_upwards with z
  have hb := h.left.hi z
  have hc := h.right.hi z
  by_cases hz : z ∈ nearSet b c δ
  · rw [indicator_of_mem hz]
    have hp : 0 ≤ 1-b z*c z := sub_nonneg.mpr ((h.left.mul h.right).hi z)
    have hv := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc)
    linarith [mul_le_mul_of_nonneg_right hs.small hp]
  rw [indicator_of_notMem hz]
  change ¬(1-δ ≤ b z ∧ 1-δ ≤ c z) at hz
  push Not at hz
  by_cases hx : 1-δ ≤ b z
  · linarith [hz hx,hs.pos]
  linarith [hs.pos]

theorem Reliable.scale (hr : Reliable μ b c κ) (h : MixLaw μ b c q)
    (hs : MixSizes δ ε κ) (t : ℝ) (ht : |t| < 1) :
    -ε ≤ Real.log (mixScale μ q t) ∨ mixMean μ (mixMask (nearSet b c δ)ᶜ q) t = 0 := by
  rcases le_or_gt |t| (1-δ/2) with h₀|h₀
  · left
    have hp : δ*(1-mixMean μ q t) ≤ 4*κ := by
      apply hr.project h.left h.right (mix_row h.test t)
      filter_upwards [h.law] with z hz
      have hu := (mix_row h.test t).hi z
      have he := pairProb_lower ⟨h.left.lo z,h.left.hi z⟩ ⟨h.right.lo z,h.right.hi z⟩ ht
      rw [← hz t ht] at he
      linarith [mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hu)]
    obtain ⟨ha,hb⟩ := loss_to_log hs hp
    have hq := (mixScale_formula h.test μ t).2.2.1
    have hh := Real.log_le_log (pow_pos (by linarith) _) hq
    rw [Real.log_pow] at hh
    push_cast at hh
    linarith
  right
  have he : mixMask (nearSet b c δ)ᶜ q t =ᵐ[μ] fun _ => 0 := by
    filter_upwards [h.law] with z hz
    by_cases h' : z ∈ (nearSet b c δ)ᶜ
    · rw [mixMask,indicator_of_mem h',hz t ht]
      exact far_support ⟨h.left.lo z,h.left.hi z⟩ ⟨h.right.lo z,h.right.hi z⟩ h' ht h₀
    rw [mixMask,indicator_of_notMem h']
  rw [mixMean,integral_congr_ae he,integral_zero]

end Midpoint
