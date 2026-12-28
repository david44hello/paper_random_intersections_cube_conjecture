-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.IntervalBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Interval
namespace Midpoint

/-- Conditional acceptance as a function of one minus the absolute midpoint. -/
def testProb (b c z : ℝ) :=
  (max (z - (1-(b+c)/2)) 0 - max (z - (1-(c-b)/2)) 0) / z

theorem integrate_piece {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (k l : ℝ) (hl : a = 0 → l = 0)
    (f : ℝ → ℝ) (he : ∀ z ∈ Icc a b, 0 < z → f z = k + l/z) :
    IntervalIntegrable (fun z => 2*z*(f z)^2) volume a b ∧
    (∫ z in a..b, 2*z*(f z)^2) =
      k^2*(b^2-a^2) + 4*k*l*(b-a) + 2*l^2*Real.log (b/a) := by
  let g := fun z : ℝ => 2*k^2*z + 4*k*l + 2*l^2*z⁻¹
  have heq : EqOn (fun z => 2*z*(f z)^2) g [[a,b]] := by
    rw [uIcc_of_le hab]
    intro z hz
    rcases (ha.trans hz.1).eq_or_lt with h | h
    · rw [← h]
      simp [g,hl (by linarith [hz.1])]
    change 2*z*(f z)^2 = 2*k^2*z + 4*k*l + 2*l^2*z⁻¹
    rw [he z hz h]
    field_simp
    ring
  have h1 : IntervalIntegrable (fun z => 2*k^2*z) volume a b :=
    (by fun_prop : Continuous (fun z : ℝ => 2*k^2*z)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun _ => 4*k*l) volume a b := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun z => 2*l^2*z⁻¹) volume a b := by
    by_cases h : a = 0
    · simp only [hl h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
      exact intervalIntegrable_const
    have hp := lt_of_le_of_ne ha (Ne.symm h)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    intro z hz
    have := (hp.trans_le hz.1).ne'
    fun_prop
  have hg : IntervalIntegrable g volume a b := (h1.add h2).add h3
  constructor
  · exact hg.congr_uIoo (heq.symm.mono uIoo_subset_uIcc_self)
  rw [intervalIntegral.integral_congr heq]
  unfold g
  have h12 : IntervalIntegrable (fun z => 2*k^2*z + 4*k*l) volume a b := h1.add h2
  rw [intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id,smul_eq_mul]
  rcases ha.eq_or_lt with h | h
  · rw [hl h.symm]; ring
  rw [integral_inv_of_pos h (h.trans_le hab)]
  ring

theorem integral_testProb {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) (m : ℝ) :
    (∫ z in (0:ℝ)..1, 2*z*(testProb b c z - m)^2) = intervalVariance b c + (b*c-m)^2 := by
  let t := 1-(b+c)/2
  let e := 1-(c-b)/2
  let f := fun z => testProb b c z - m
  have ht : 0 ≤ t := by unfold t; linarith
  have hte : t ≤ e := by unfold t e; linarith
  have he : 0 < e := by unfold e; linarith
  have he' : e ≤ 1 := by unfold e; linarith
  have hd : e - t = b := by unfold e t; ring
  have hprob (z) : f z = (max (z-t) 0 - max (z-e) 0)/z - m := rfl
  have h₁ := integrate_piece le_rfl ht (-m) 0 (fun _ => rfl) f (by
    intro z hz _
    rw [hprob,max_eq_right (sub_nonpos.mpr hz.2),max_eq_right (sub_nonpos.mpr (hz.2.trans hte))]
    ring)
  have h₂ := integrate_piece ht hte (1-m) (-t) (fun h => by rw [h,neg_zero]) f (by
    intro z hz hz'
    rw [hprob,max_eq_left (sub_nonneg.mpr hz.1),max_eq_right (sub_nonpos.mpr hz.2)]
    field_simp
    ring)
  have h₃ := integrate_piece he.le he' (-m) b (fun h => (he.ne' h).elim) f (by
    intro z hz _
    rw [hprob,max_eq_left (sub_nonneg.mpr (hte.trans hz.1)),max_eq_left (sub_nonneg.mpr hz.1),
      show z-t-(z-e) = b by linarith]
    ring)
  change (∫ z in (0:ℝ)..1, 2*z*(f z)^2) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (h₁.1.trans h₂.1) h₃.1,
    ← intervalIntegral.integral_add_adjacent_intervals h₁.1 h₂.1, h₁.2,h₂.2,h₃.2,one_div,Real.log_inv]
  unfold t e intervalVariance
  dsimp only
  ring

theorem testProb_variance {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (∫ z in (0:ℝ)..1, 2*z*(testProb b c z - b*c)^2) = intervalVariance b c := by
  rw [integral_testProb hb hbc hc]; ring

end Midpoint
