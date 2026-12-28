-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

private lemma log_chord {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * Real.log a + t * Real.log b ≤
      Real.log ((1 - t) * a + t * b) := by
  let c : ℝ := (1 - t) * a + t * b
  have hc : 0 < c := by
    dsimp [c]
    rcases lt_or_eq_of_le ht' with hlt | heq
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr hlt) ha)
        (mul_nonneg ht (le_of_lt hb))
    · simpa [heq] using hb
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hc)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hc)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hc)] at h₁
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt hc)] at h₂
  have hw₁ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht')
  have hw₂ := mul_le_mul_of_nonneg_left h₂ ht
  have hsum : (1 - t) * (a / c - 1) + t * (b / c - 1) = 0 := by
    calc
      (1 - t) * (a / c - 1) + t * (b / c - 1) =
          ((1 - t) * a + t * b) / c - 1 := by ring
      _ = 0 := by
        change c / c - 1 = 0
        rw [div_self (ne_of_gt hc)]
        ring
  change (1 - t) * Real.log a + t * Real.log b ≤ Real.log c
  nlinarith only [hw₁, hw₂, hsum]

private lemma log_one_add_polynomial {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.log 4 - 1 - 3 / 2 * Real.log (1 + x) ≤
      2 / 5 - 207 / 200 * x - 3 / 16 * x * (1 - x) := by
  have hlow2 : (69 : ℝ) / 100 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hhigh2 : Real.log 2 ≤ (139 : ℝ) / 200 := by
    linarith [Real.log_two_lt_d9]
  have hlog4 : Real.log (4 : ℝ) ≤ 139 / 100 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log (2 : ℝ) := by
        simp only [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 139 / 100 := by linarith
  have hpower :
      Real.log ((2 : ℝ) ^ 4) ≤ Real.log (((3 : ℝ) / 2) ^ 7) :=
    Real.log_le_log (by norm_num) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hpower
  have hlog32 : (39 : ℝ) / 100 ≤ Real.log ((3 : ℝ) / 2) := by
    linarith
  by_cases hhalf : x ≤ (1 : ℝ) / 2
  · have hc := log_chord
      (a := 1) (b := (3 : ℝ) / 2) (t := 2 * x)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    have heq :
        (1 - 2 * x) * (1 : ℝ) + (2 * x) * ((3 : ℝ) / 2) =
          1 + x := by ring
    rw [heq, Real.log_one] at hc
    have hp := mul_le_mul_of_nonneg_left hlog32
      (show 0 ≤ 2 * x by linarith)
    have hlower : (78 : ℝ) / 100 * x ≤ Real.log (1 + x) := by
      nlinarith only [hc, hp]
    nlinarith only [hlog4, hlower, sq_nonneg (x - (7 : ℝ) / 50)]
  · have hc := log_chord
      (a := (3 : ℝ) / 2) (b := 2) (t := 2 * x - 1)
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    have heq :
        (1 - (2 * x - 1)) * ((3 : ℝ) / 2) + (2 * x - 1) * 2 =
          1 + x := by ring
    rw [heq] at hc
    have hp := mul_le_mul_of_nonneg_left hlog32
      (show 0 ≤ 1 - (2 * x - 1) by linarith)
    have hq := mul_le_mul_of_nonneg_left hlow2
      (show 0 ≤ 2 * x - 1 by linarith)
    have hlower :
        (3 : ℝ) / 5 * x + 9 / 100 ≤ Real.log (1 + x) := by
      nlinarith only [hc, hp, hq]
    nlinarith only [hlog4, hlower, sq_nonneg (x - (43 : ℝ) / 50)]

theorem log_ceiling {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (3:ℝ)/20 ≤ 2/5 - 207/200*x - 3/16*x*(1-x) - Real.log (1-x)/2 ∧
    Real.log 4 - 1 - 3/2 * Real.log (1+x) - Real.log (1-x)/2 ≤
      2/5 - 207/200*x - 3/16*x*(1-x) - Real.log (1-x)/2 := by
  constructor
  · have hp : 0 < 1 - x := by linarith
    have ht : Real.log (1 - x) ≤ 1 - 2 * x - Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos
        (mul_pos (show (0 : ℝ) < 2 by norm_num) hp)
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hp)] at h
      linarith
    have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    nlinarith only [ht, hlog2, sq_nonneg (x - (89 : ℝ) / 150)]
  · have h := log_one_add_polynomial hx (le_of_lt hx')
    linarith only [h]

end Midpoint
