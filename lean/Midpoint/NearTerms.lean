-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BoundedTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {a δ m κ ε : ℝ} {b c : α → ℝ} {q : ℝ → α → ℝ}

def missTerm (δ m b c : ℝ) := longDev δ m b ^ 2 * (1-nearMark δ c)
def nearTerm (δ m b c : ℝ) :=
  (longDev δ m b + longDev δ m c)^2 - 51*(missTerm δ m b c + missTerm δ m c b)
def nearTest (δ b c a : ℝ) := if 1-δ ≤ b ∧ 1-δ ≤ c then (b+c-a)^2 else 0

theorem miss_bdd (hb : UnitTest b) (hc : UnitTest c) (hm : m ∈ Icc (0:ℝ) 1) (δ : ℝ) :
    BTest (fun z => missTerm δ m (b z) (c z)) :=
  (longDev_bdd hb hm δ).sq.mul (nearMark_unit hc δ).compl.bdd

theorem nearTerm_bdd (hb : UnitTest b) (hc : UnitTest c) (hm : m ∈ Icc (0:ℝ) 1) (δ : ℝ) :
    BTest (fun z => nearTerm δ m (b z) (c z)) :=
  ((longDev_bdd hb hm δ).add (longDev_bdd hc hm δ)).sq.sub
    (((miss_bdd hb hc hm δ).add (miss_bdd hc hb hm δ)).scale _)

theorem nearTest_bdd (hb : UnitTest b) (hc : UnitTest c) (δ a : ℝ) :
    BTest (fun z => nearTest δ (b z) (c z) a) := by
  have h : MeasurableSet (nearSet b c δ) :=
    (measurableSet_le measurable_const hb.meas).inter (measurableSet_le measurable_const hc.meas)
  have he : (fun z => nearTest δ (b z) (c z) a) =
      (nearSet b c δ).indicator (fun z => (b z + c z - a)^2) := by
    ext z; simp [nearSet,nearTest,indicator]
  rw [he]
  exact (((hb.bdd.add hc.bdd).sub (BTest.const a)).sq).mask h

theorem near_scalar (δ m b c a : ℝ) :
    nearTerm δ m b c - (2*(a-2*m))*(longDev δ m b + longDev δ m c) +
      (a-2*m)^2 * (nearMark δ b * nearMark δ c - 1/50) ≤ nearTest δ b c a := by
  unfold nearTerm missTerm nearMark nearTest longDev
  by_cases hb : 1-δ ≤ b <;> by_cases hc : 1-δ ≤ c
  · simp only [hb,hc,ite_true,and_self]
    nlinarith only [sq_nonneg (a-2*m)]
  · simp only [hb,hc,ite_true,ite_false,and_false]
    nlinarith only [sq_nonneg (50*(b-m)+(a-2*m))]
  · simp only [hb,hc,ite_true,ite_false,false_and]
    nlinarith only [sq_nonneg (50*(c-m)+(a-2*m))]
  simp only [hb,hc,ite_false,false_and]
  nlinarith only [sq_nonneg (a-2*m)]

def nearLower (μ : Measure α) (δ m : ℝ) (b c : α → ℝ) :=
  (∫ z, nearTerm δ m (b z) (c z) ∂μ) - 22/5 * (∫ z, longDev δ m (b z) ∂μ)^2

theorem near_indicator (δ b c : ℝ) :
    nearMark δ b * nearMark δ c = if 1-δ ≤ b ∧ 1-δ ≤ c then 1 else 0 := by
  unfold nearMark
  split_ifs <;> simp_all

theorem Reliable.mark (hr : Reliable μ b c κ) (h : MixLaw μ b c q)
    (hs : MixSizes δ ε κ) : 99/100 ≤ ∫ z, nearMark δ (b z)*nearMark δ (c z) ∂μ := by
  refine (hr.near_mass h hs).1.trans ?_
  refine integral_mono ((h.left.mul h.right).mask (h.near_meas δ)).int
    ((nearMark_unit h.left δ).mul (nearMark_unit h.right δ)).int ?_
  intro z
  change (nearSet b c δ).indicator (fun t => b t*c t) z ≤ nearMark δ (b z)*nearMark δ (c z)
  rw [near_indicator]
  by_cases hz : z ∈ nearSet b c δ
  · rw [indicator_of_mem hz,ite_eq_left (show 1-δ ≤ b z ∧ 1-δ ≤ c z from hz)]
    exact (h.left.mul h.right).hi _
  rw [indicator_of_notMem hz,ite_eq_right (show ¬ (1-δ ≤ b z ∧ 1-δ ≤ c z) from hz)]

theorem near_lower_raw (hb : UnitTest b) (hc : UnitTest c) (hm : m ∈ Icc (0:ℝ) 1)
    (hs : (∫ z, longDev δ m (c z) ∂μ) = ∫ z, longDev δ m (b z) ∂μ)
    (hn : 99/100 ≤ ∫ z, nearMark δ (b z)*nearMark δ (c z) ∂μ) (a : ℝ) :
    nearLower μ δ m b c ≤ ∫ z, nearTest δ (b z) (c z) a ∂μ := by
  let u := a-2*m
  have hA := longDev_bdd hb hm δ
  have hB := longDev_bdd hc hm δ
  have hT := nearTerm_bdd hb hc hm δ
  have hN := (nearMark_unit hb δ).mul (nearMark_unit hc δ)
  have h₁ := hT.sub ((hA.add hB).scale (2*u))
  have h₂ := (hN.bdd.sub (BTest.const (1/50))).scale (u^2)
  have he := integral_mono ((h₁.add h₂).int (μ := μ)) (nearTest_bdd hb hc δ a).int
    (fun z => near_scalar δ m (b z) (c z) a)
  rw [integral_add h₁.int h₂.int,integral_sub hT.int ((hA.add hB).scale (2*u)).int,
    integral_const_mul,integral_add hA.int hB.int,hs,integral_const_mul,
    integral_sub hN.int (integrable_const _),integral_const,probReal_univ,one_smul] at he
  let v := ∫ z, longDev δ m (b z) ∂μ
  have hh : 0 ≤ 97/100*u^2 - 4*u*v + 22/5*v^2 := by
    nlinarith only [sq_nonneg (97*u-200*v),sq_nonneg v]
  unfold nearLower
  unfold v at hh
  linarith only [he,hh,mul_le_mul_of_nonneg_left hn (sq_nonneg u)]

theorem near_lower_band (hr : Reliable μ b c κ) (h : MixLaw μ b c q) (hs : MixSizes δ ε κ)
    (hm : m ∈ Icc (0:ℝ) 1)
    (he : (∫ z, longDev δ m (c z) ∂μ) = ∫ z, longDev δ m (b z) ∂μ)
    (t : ℝ) (ht : t ∈ Icc (1/2) (1-2*δ)) (a : ℝ) :
    nearLower μ δ m b c / (8*(1-t)^2) ≤ ∫ z, nearSquare (nearSet b c δ) (q t) a z ∂μ := by
  have hp : 0 < 1-t := by linarith [ht.2,hs.pos]
  have hv := near_lower_raw h.left h.right hm he (hr.mark h hs) (2*t+2*(1-t)*a)
  have hl := mix_row h.test t
  have hi := (hl.bdd.mul ((hl.bdd.sub (BTest.const a)).sq)).mask (h.near_meas δ)
  refine (div_le_div_of_nonneg_right hv (by positivity)).trans ?_
  rw [← integral_div]
  apply integral_mono_ae ((nearTest_bdd h.left h.right δ _).int.div_const _) hi.int
  filter_upwards [h.law] with z hz
  by_cases hn : z ∈ nearSet b c δ
  · have hn' : 1-δ ≤ b z ∧ 1-δ ≤ c z := hn
    change nearTest δ (b z) (c z) _ / _ ≤ (nearSet b c δ).indicator _ z
    rw [nearTest,ite_eq_left hn',indicator_of_mem hn]
    have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith⟩
    simp only [hz t ht']
    exact near_pair_gain hs.pos hs.small ⟨hn'.1,h.left.hi z⟩ ⟨hn'.2,h.right.hi z⟩ ht a
  have hn' : ¬(1-δ ≤ b z ∧ 1-δ ≤ c z) := hn
  simp only [nearTest,ite_eq_right hn',indicator_of_notMem hn,zero_div,le_refl]

end Midpoint
