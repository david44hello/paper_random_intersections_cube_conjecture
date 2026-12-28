-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.NearTerms

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {b c : α → ℝ} {q : ℝ → α → ℝ} {δ ε κ a m : ℝ}

def farPay (a δ ε b c : ℝ) :=
  bonusPair a δ b c - 3*ε*(tinyMark δ b + tinyMark δ c)

def bandFactor (δ : ℝ) := Real.log (1/(4*δ))/8

theorem bandFactor_nonneg (hs : MixSizes δ ε κ) : 0 ≤ bandFactor δ := by
  have hp := hs.pos
  exact div_nonneg (Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith [hs.small])))
    (by norm_num)

theorem bonusPair_bdd (hb : UnitTest b) (hc : UnitTest c) (a δ : ℝ) :
    BTest (fun z => bonusPair a δ (b z) (c z)) :=
  ((farBonus_bdd hb a δ).mul hc.bdd).add (hb.bdd.mul (farBonus_bdd hc a δ))

theorem farPay_bdd (hb : UnitTest b) (hc : UnitTest c) (a δ ε : ℝ) :
    BTest (fun z => farPay a δ ε (b z) (c z)) :=
  (bonusPair_bdd hb hc a δ).sub
    (((tinyMark_unit hb δ).bdd.add (tinyMark_unit hc δ).bdd).scale _)

theorem off_limit {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hh : ¬(1-δ ≤ x ∧ 1-δ ≤ y)) : x*y ≤ tinyMark δ x + tinyMark δ y := by
  have h₁ : 0 ≤ tinyMark δ x := by unfold tinyMark; split <;> norm_num
  have h₂ : 0 ≤ tinyMark δ y := by unfold tinyMark; split <;> norm_num
  rcases hx.1.eq_or_lt with he|hp
  · rw [show x*y = 0 by rw [← he,zero_mul]]; exact add_nonneg h₁ h₂
  rcases hy.1.eq_or_lt with he|hq
  · rw [show x*y = 0 by rw [← he,mul_zero]]; exact add_nonneg h₁ h₂
  have hl : x*y ≤ 1 := (mul_le_of_le_one_left hy.1 hx.2).trans hy.2
  by_cases h : 1-δ ≤ x
  · have h' : y < 1-δ := lt_of_not_ge fun h' => hh ⟨h,h'⟩
    have hv : tinyMark δ y = 1 := ite_eq_left (And.intro hq h')
    linarith
  have hv : tinyMark δ x = 1 := ite_eq_left (And.intro hp (lt_of_not_ge h))
  linarith

theorem farPay_le (h : MixLaw μ b c q) (hs : MixSizes δ ε κ) (a : ℝ) :
    let N := nearSet b c δ
    (∫ z, farPay a δ ε (b z) (c z) ∂μ) ≤
      ∫ z, farYield (Nᶜ.indicator (fun t => b t*c t)) (mixMask Nᶜ q) ε z ∂μ := by
  intro N
  have hn : MeasurableSet N := h.near_meas δ
  apply integral_mono_ae (farPay_bdd h.left h.right a δ ε).int
    (farYield_int (mixMask_unit h.test hn.compl) ((h.left.mul h.right).mask hn.compl) μ ε)
  filter_upwards [h.law] with z hz
  have hb : b z ∈ Icc (0:ℝ) 1 := ⟨h.left.lo z,h.left.hi z⟩
  have hc : c z ∈ Icc (0:ℝ) 1 := ⟨h.right.lo z,h.right.hi z⟩
  by_cases he : z ∈ N
  · have h₁ : 1-δ ≤ b z ∧ 1-δ ≤ c z := he
    have h₂ : tinyMark δ (b z) = 0 := ite_eq_right fun hh => (not_lt.mpr h₁.1) hh.2
    have h₃ : tinyMark δ (c z) = 0 := ite_eq_right fun hh => (not_lt.mpr h₁.2) hh.2
    simp [farPay,bonusPair,bonus_off a h₁.1,bonus_off a h₁.2,h₂,h₃,farYield,mixMask,he,mulLog]
  have hp := hs.eps
  have hg := bonus_yield (mix_col h.test z) a ε hs.pos hs.small hb hc
    (triangular_ae.mono fun t ht => hz t ht) he
  simp only [farPay,farYield,mixMask,indicator_of_mem (show z ∈ Nᶜ from he)]
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (off_limit hb hc he) (by positivity)) _).trans hg

def stepPay (a δ ε m b c : ℝ) :=
  bandFactor δ * nearTerm δ m b c + farPay a δ ε b c

def conditionalPay (μ : Measure α) (a δ ε m : ℝ) (b c : α → ℝ) :=
  (∫ z, stepPay a δ ε m (b z) (c z) ∂μ) -
    (bandFactor δ*(22/5)) * (∫ z, longDev δ m (b z) ∂μ)^2

def totalGain (μ : Measure α) (q : ℝ → α → ℝ) (b c : α → ℝ) :=
  (∫ t, mixPivot μ q t ∂triangular) + 2 * mixInfo μ q (fun z => b z*c z)

theorem stepPay_bdd (hb : UnitTest b) (hc : UnitTest c) (hm : m ∈ Icc (0:ℝ) 1)
    (a δ ε : ℝ) : BTest (fun z => stepPay a δ ε m (b z) (c z)) :=
  ((nearTerm_bdd hb hc hm δ).scale _).add (farPay_bdd hb hc a δ ε)

theorem conditional_lower (hr : Reliable μ b c κ) (h : MixLaw μ b c q)
    (hs : MixSizes δ ε κ) (hm : m ∈ Icc (0:ℝ) 1) (a : ℝ)
    (hi : Integrable (mixPivot μ q) triangular)
    (he : (∫ z, longDev δ m (c z) ∂μ) = ∫ z, longDev δ m (b z) ∂μ) :
    conditionalPay μ a δ ε m b c ≤ totalGain μ q b c := by
  obtain ⟨h₀,hl⟩ := hr.near_mass h hs
  have ht := gain_from_band (ε := ε) h.test (h.near_meas δ) (h.left.mul h.right)
    h.average (by linarith) (by linarith [hs.eps]) hi
    (hr.scale h hs) hs.pos hs.small (near_lower_band hr h hs hm he)
  have hh := (add_le_add (le_refl _) (farPay_le h hs a)).trans ht
  unfold conditionalPay stepPay
  rw [integral_add ((nearTerm_bdd h.left h.right hm δ).int.const_mul _)
    (farPay_bdd h.left h.right a δ ε).int,integral_const_mul]
  refine le_trans ?_ hh
  unfold bandFactor nearLower
  exact le_of_eq (by ring)

theorem totalGain_nonneg (h : MixLaw μ b c q) :
    0 ≤ totalGain μ q b c := by
  refine add_nonneg (integral_nonneg fun t => ?_) (mul_nonneg (by norm_num)
    (mixInfo_nonneg h.test h.average))
  have hn : MeasurableSet (univ : Set α) := MeasurableSet.univ
  have he : mixMean μ (mixMask univᶜ q) t = 0 := by simp [mixMean,mixMask]
  have hh := splitGain_lower (μ := μ) (t := t) (ε := 0) h.test hn (Or.inr he)
  have hp : 0 ≤ ∫ z, nearSquare univ (q t) (Real.sqrt (mixScale μ q t)) z ∂μ :=
    integral_nonneg (indicator_nonneg (fun z _ =>
      mul_nonneg ((mix_row h.test t).lo _) (sq_nonneg _)))
  simpa [splitGain,mixMean,mixThird,mixLog,mixMask,mulLog] using hp.trans hh

end Midpoint
