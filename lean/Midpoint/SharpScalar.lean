-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Acceptance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Interval
namespace Midpoint

theorem U_pos {b : ℝ} (hb : 0 < b) (hb' : b < 1) : 0 < U b := by
  have he := sub_pos.mpr hb'
  have h := zero_lt_one.trans_le (L_pos he (sub_le_self 1 hb.le))
  exact lt_of_lt_of_le (by positivity) (U_coercive hb.le hb'.le)

theorem U_near_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    U (1-t) ≤ t^2*(Real.log 2 - Real.log t) := by
  have h : 0 < (2-t)/2 := by linarith
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) (sq_nonneg (2-t))
  unfold U
  rw [show 1+(1-t) = 2-t by ring, sub_sub_cancel, Real.log_div ht.ne' (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg t),sq_nonneg t]

theorem one_near_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t^2*(-Real.log t/2-1) ≤ intervalVariance (1-t) 1 := by
  have h : 0 < 1-t/2 := by linarith
  have h₂ : 1 ≤ 2-t := by linarith
  have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) (sq_nonneg (1-t))
  have hl := mul_nonneg (sq_nonneg t) (Real.log_nonneg h₂)
  unfold intervalVariance
  dsimp only
  rw [show 1-(1-t+1)/2 = t/2 by ring,sub_sub_cancel,
    show (1-t/2)/(t/2) = (2-t)/t by field_simp,
    Real.log_div (by linarith : 2-t ≠ 0) ht.ne']
  linarith [pow_pos ht 3]

theorem both_near_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t^2*(-2*Real.log t-3) ≤ intervalVariance (1-t) (1-t) := by
  rw [diagonal_value,diagonalValue,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith

theorem sharp_scalar {c d : ℝ} (hc : c < 1/6) (hd : d < 2/3) :
    ∃ b ∈ Ioo (0:ℝ) 1, 0 < U b ∧
      c * (3*U b) < intervalVariance b 1 ∧ d * (3*U b) < intervalVariance b b := by
  let C := max c 0
  let D := max d 0
  have hc' : 0 < 1/2-3*C := by
    have h : C < 1/6 := max_lt hc (by norm_num)
    linarith
  have hd' : 0 < 2-3*D := by
    have h : D < 2/3 := max_lt hd (by norm_num)
    linarith
  obtain ⟨N,hN⟩ := exists_gt (max 0 (max ((1+3*C*Real.log 2)/(1/2-3*C))
    ((3+3*D*Real.log 2)/(2-3*D))))
  simp only [max_lt_iff] at hN
  have h1 := (div_lt_iff₀ hc').mp hN.2.1
  have h2 := (div_lt_iff₀ hd').mp hN.2.2
  let t := Real.exp (-N)
  have ht : 0 < t := Real.exp_pos _
  have ht' : t < 1 := Real.exp_lt_one_iff.mpr (by linarith [hN.1])
  have he : Real.log t = -N := Real.log_exp _
  have hb := sub_pos.mpr ht'
  have hb' : 1-t < 1 := sub_lt_self _ ht
  have hp := U_pos hb hb'
  have hu := U_near_one ht ht'.le
  refine ⟨1-t,⟨hb,hb'⟩, hp, ?_, ?_⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity : 0 ≤ 3*U (1-t)))
    refine lt_of_lt_of_le ?_ (one_near_one ht ht'.le)
    calc
      _ ≤ C*(3*(t^2*(Real.log 2 - Real.log t))) := by
        have hC : 0 ≤ C := le_max_right _ _
        change C * _ ≤ _
        gcongr
      _ = t^2*(3*C*(Real.log 2 - Real.log t)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by rw [he]; linarith) (sq_pos_of_pos ht)
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left d 0) (by positivity : 0 ≤ 3*U (1-t)))
    refine lt_of_lt_of_le ?_ (both_near_one ht ht'.le)
    calc
      _ ≤ D*(3*(t^2*(Real.log 2 - Real.log t))) := by
        have hD : 0 ≤ D := le_max_right _ _
        change D * _ ≤ _
        gcongr
      _ = t^2*(3*D*(Real.log 2 - Real.log t)) := by ring
      _ < _ := mul_lt_mul_of_pos_left (by rw [he]; linarith) (sq_pos_of_pos ht)

theorem pairTest_variance {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (∫ z in (0:ℝ)..1, 2*z*(Face.marginal.real (pairTest (1-z) b c) - b*c)^2) =
      intervalVariance b c := by
  rw [← testProb_variance hb hbc hc]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro z hz
  have h : 0 ≤ 1-z := sub_nonneg.mpr hz.2.le
  have hs : |1-z| < 1 := by rw [abs_of_nonneg h]; linarith [hz.1]
  dsimp only
  rw [pairTest_ordered hs hb hbc hc, abs_of_nonneg h, sub_sub_cancel]

end Midpoint
