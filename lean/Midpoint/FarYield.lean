-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.PivotSplit
public import Midpoint.CornerLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {a b c t δ ε : ℝ}

def farBonus (a δ b : ℝ) := farLog a δ b + δ^2/4 * farCube a δ b
def bonusPair (a δ b c : ℝ) := farBonus a δ b * c + b * farBonus a δ c
def farPair (δ b c : ℝ) := if 1-δ ≤ b ∧ 1-δ ≤ c then (0:ℝ) else b*c

theorem far_support (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hf : ¬(1-δ ≤ b ∧ 1-δ ≤ c)) (ht : |t| < 1) (ht' : 1-δ/2 < |t|) :
    pairProb b c t = 0 := by
  have he : b+c-2*|t| ≤ 0 := by
    push Not at hf
    by_cases h : 1-δ ≤ b
    · linarith [hf h,hb.2]
    linarith [hc.2]
  have hw : upperEnd t b c - lowerEnd t b c ≤ 0 := by
    rcases le_total b c with h|h
    · rw [width_formula h]
      exact (min_le_right _ _).trans he
    rw [width_swap,width_formula h]
    exact (min_le_right _ _).trans (by linarith)
  rw [pairProb,pairTest_measure ht hb.2 hc.2,max_eq_right hw,zero_div]

theorem retained_band (hd : 0 < δ) (hd' : δ ≤ 1/4) :
    triangular.real {t | |t| ≤ 1-δ/2} = 1-δ^2/4 := by
  have h := triangular_tail (b := 1-δ/2) (by linarith) (by linarith) (g := fun _ => 1)
    continuous_const
  simp only [mul_one,sub_sub_cancel,integral_id,setIntegral_const,smul_eq_mul] at h
  rw [show {t : ℝ | |t| ≤ 1-δ/2} = {t : ℝ | 1-δ/2 < |t|}ᶜ by ext; simp,
    measureReal_compl (show MeasurableSet {t : ℝ | 1-δ/2 < |t|} from measurableSet_lt measurable_const measurable_id.abs),probReal_univ]
  linarith

theorem far_cubic {q : ℝ → ℝ} (hq : UnitTest q) {m : ℝ}
    (hm : 0 ≤ m) (he : (∫ t, q t ∂triangular) = m) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hs : ∀ᵐ t ∂triangular, 1-δ/2 < |t| → q t = 0) :
    (1+δ^2/2)*m^3 ≤ ∫ t, q t^3 ∂triangular := by
  let I := {t : ℝ | |t| ≤ 1-δ/2}
  have hi : MeasurableSet I := measurableSet_le measurable_id.abs measurable_const
  have hi' := (integrable_const (μ := triangular) (2*m^3)).indicator hi
  have hl : (∫ t, 3*m^2*q t - I.indicator (fun _ => 2*m^3) t ∂triangular) ≤
      ∫ t, q t ^ 3 ∂triangular := by
    apply integral_mono_ae ((hq.int.const_mul _).sub hi') (hq.natpow 3).int
    filter_upwards [hs] with t ht
    change 3*m^2*q t - I.indicator (fun _ => 2*m^3) t ≤ q t ^ 3
    by_cases hx : t ∈ I
    · rw [indicator_of_mem hx]
      nlinarith only [mul_nonneg (sq_nonneg (q t-m)) (show 0 ≤ q t+2*m by linarith [hq.lo t])]
    rw [indicator_of_notMem hx,ht (lt_of_not_ge hx)]
    norm_num
  rw [integral_sub (hq.int.const_mul _) hi',integral_const_mul,he,integral_indicator hi,
    setIntegral_const,smul_eq_mul,retained_band hd hd'] at hl
  linarith only [hl]

theorem bonus_off (a : ℝ) (h : 1-δ ≤ b) : farBonus a δ b = 0 := by
  have hh : b ∉ Ico a (1-δ) := fun hb => (not_lt.mpr h) hb.2
  simp [farBonus,farLog,farCube,hh]

theorem bonus_nonneg (a δ : ℝ) (hb : b ∈ Icc (0:ℝ) 1) : 0 ≤ farBonus a δ b :=
  add_nonneg (farLog_bounds hb a δ).1 (mul_nonneg (by positivity) (farCube_bounds hb a δ).1)

theorem bonus_one (a : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) :
    farBonus a δ b*c ≤ b * remainder (b^2)*c + δ^2/4*(b*c)^3 +
      (b*c)/2*((1-b^2)*(1-c^2)) := by
  have hp := mul_nonneg hb.1 hc.1
  have h₁ : 0 ≤ 1-c^2 := sub_nonneg.mpr (pow_le_one₀ hc.1 hc.2)
  have h₂ : 0 ≤ 1-b^2 := sub_nonneg.mpr (pow_le_one₀ hb.1 hb.2)
  by_cases h : b ∈ Ico a (1-δ)
  · have he : δ^2/4*b^2 ≤ (1-b^2)/2 := by
      have hu : b^2 ≤ b := pow_le_of_le_one hb.1 hb.2 (by decide : (2:ℕ) ≠ 0)
      nlinarith [mul_le_of_le_one_right (sq_nonneg δ) (pow_le_one₀ hb.1 hb.2 (n := 2)),h.2]
    rw [farBonus,farLog,farCube,indicator_of_mem h,indicator_of_mem h]
    linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hp h₁)]
  rw [farBonus,farLog,farCube,indicator_of_notMem h,indicator_of_notMem h,mul_zero,add_zero,zero_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (scalar_cost hb).1 hc.1)
    (mul_nonneg (by positivity) (pow_nonneg hp _)))
    (mul_nonneg (div_nonneg hp (by norm_num)) (mul_nonneg h₂ h₁))

theorem bonus_bound (a : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hb : b ∈ Icc (0:ℝ) 1)
    (hc : c ∈ Icc (0:ℝ) 1) :
    bonusPair a δ b c ≤ (1+δ^2/2)*(b*c)^3 - b*c - 2*mulLog (b*c) := by
  have he (x : ℝ) : x*remainder (x^2) = x^3-x-2*mulLog x := by
    rw [remainder,Real.log_pow,mulLog]; push_cast; ring
  have h₁ := bonus_one a hd hd' hb hc
  have h₂ := bonus_one a hd hd' hc hb
  rw [he] at h₁ h₂
  rw [bonusPair,mulLog_product]
  linarith only [h₁,h₂]

theorem bonus_yield {q : ℝ → ℝ} (hq : UnitTest q) (a ε : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (hq' : ∀ᵐ t ∂triangular, q t = pairProb b c t) (hs : ¬ (1-δ ≤ b ∧ 1-δ ≤ c)) :
    bonusPair a δ b c - 3*ε*(b*c) ≤
      (∫ t, q t^3 ∂triangular) - (1+3*ε)*(b*c) - 2*mulLog (b*c) := by
  have h := far_cubic hq (mul_nonneg hb.1 hc.1) ((integral_congr_ae hq').trans
    (pair_mean hb hc)) hd hd' (by
      filter_upwards [triangular_ae,hq'] with t ht he
      exact fun h => he.trans (far_support hb hc hs ht h))
  linarith only [h,bonus_bound a hd hd' hb hc]

end Midpoint
