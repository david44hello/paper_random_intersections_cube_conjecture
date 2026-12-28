-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LocalGain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {δ ε κ m a : ℝ}

def bothErrors (m x y : ℝ) := x*y*((x-m)^2 + (y-m)^2)
def badFactor (a δ : ℝ) := 4*bandFactor δ + 12/(a*δ^2)

theorem badFactor_pos (hs : MixSizes δ ε κ) (ha : 0 < a) : 0 < badFactor a δ := by
  have hk := bandFactor_nonneg hs
  have hd := hs.pos
  unfold badFactor
  positivity

theorem bothErrors_bdd {b c : α → ℝ} (hb : UnitTest b) (hc : UnitTest c) (m : ℝ) :
    BTest (fun z => bothErrors m (b z) (c z)) :=
  (hb.mul hc).bdd.mul (((hb.bdd.sub (BTest.const m)).sq).add ((hc.bdd.sub (BTest.const m)).sq))

theorem nearTerm_upper {x y : ℝ} (hd : δ ≤ 1/4) (m : ℝ)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    nearTerm δ m x y ≤ 4*bothErrors m x y := by
  have hp : 0 ≤ 4*bothErrors m x y := by
    unfold bothErrors
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hx.1 hy.1)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  by_cases h₁ : 1-δ ≤ x <;> by_cases h₂ : 1-δ ≤ y
  · have hb : 1/2 ≤ x*y := by
      nlinarith [mul_le_mul (show 3/4 ≤ x by linarith) (show 3/4 ≤ y by linarith)
        (by norm_num) hx.1]
    simp only [nearTerm,missTerm,longDev,nearMark,ite_eq_left h₁,ite_eq_left h₂,
      sub_self,mul_zero,add_zero,sub_zero,bothErrors]
    linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg (x-m)) (sq_nonneg (y-m))),
      sq_nonneg (x-y)]
  · refine le_trans ?_ hp
    simp [nearTerm,missTerm,longDev,nearMark,h₁,h₂]
    nlinarith [sq_nonneg (x-m)]
  · refine le_trans ?_ hp
    simp [nearTerm,missTerm,longDev,nearMark,h₁,h₂]
    nlinarith [sq_nonneg (y-m)]
  refine le_trans ?_ hp
  simp [nearTerm,missTerm,longDev,nearMark,h₁,h₂]

theorem bonus_error (ha : 0 < a) (hd : 0 < δ) (hd' : δ ≤ 1/4) (hm : 1-δ/2 ≤ m)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    farBonus a δ x ≤ 12/(a*δ^2) * (x*(x-m)^2) := by
  by_cases h : x ∈ Ico a (1-δ)
  · have hl : farBonus a δ x ≤ 3 := by
      unfold farBonus
      have hh := mul_le_mul_of_nonneg_left (farCube_bounds hx a δ).2 (sq_nonneg δ)
      nlinarith only [hh, (farLog_bounds hx a δ).2,
        pow_le_pow_left₀ hd.le hd' 2]
    refine hl.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hs : (δ/2)^2 ≤ (x-m)^2 := by nlinarith [h.2,sq_nonneg (m-x-δ/2)]
    linarith only [mul_le_mul h.1 hs (sq_nonneg _) hx.1]
  rw [farBonus,farLog,farCube,indicator_of_notMem h,indicator_of_notMem h,
    mul_zero,add_zero]
  exact mul_nonneg (by positivity) (mul_nonneg hx.1 (sq_nonneg _))

theorem stepPay_upper (hs : MixSizes δ ε κ) (ha : 0 < a) (hm : 1-δ/2 ≤ m)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    stepPay a δ ε m x y ≤ badFactor a δ * bothErrors m x y := by
  have he : 0 ≤ 3*ε*(tinyMark δ x + tinyMark δ y) := by
    have hp := hs.eps
    unfold tinyMark
    split_ifs <;> positivity
  have h₁ := mul_le_mul_of_nonneg_right (bonus_error ha hs.pos hs.small hm hx) hy.1
  have h₂ := mul_le_mul_of_nonneg_left (bonus_error ha hs.pos hs.small hm hy) hx.1
  have h₃ := mul_le_mul_of_nonneg_left (nearTerm_upper hs.small m hx hy) (bandFactor_nonneg hs)
  unfold stepPay farPay bonusPair badFactor
  unfold bothErrors at *
  linarith only [h₁,h₂,h₃,he]

theorem conditional_upper (hs : MixSizes δ ε κ) (ha : 0 < a) (hm : m ∈ Icc (1-δ/2) 1)
    {b c : α → ℝ} (hb : UnitTest b) (hc : UnitTest c) (μ : Measure α) [IsProbabilityMeasure μ] :
    conditionalPay μ a δ ε m b c ≤ badFactor a δ * ∫ z, bothErrors m (b z) (c z) ∂μ := by
  unfold conditionalPay
  have hm' : m ∈ Icc (0:ℝ) 1 := ⟨by linarith [hm.1,hs.small],hm.2⟩
  refine (sub_le_self _ (mul_nonneg (mul_nonneg (bandFactor_nonneg hs) (by norm_num))
    (sq_nonneg _))).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (stepPay_bdd hb hc hm' a δ ε).int ((bothErrors_bdd hb hc m).int.const_mul _)
    fun z => stepPay_upper hs ha hm.1 ⟨hb.lo z,hb.hi z⟩ ⟨hc.lo z,hc.hi z⟩

end Midpoint
