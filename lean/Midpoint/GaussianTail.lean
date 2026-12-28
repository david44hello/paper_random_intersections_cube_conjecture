-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.UnitLDL
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

private lemma tiny_variance_exp_small :
    Real.exp ((3 : ℝ) / 10000) ≤ (3 : ℝ) / 2 := by
  have hfour : (Real.exp ((3 : ℝ) / 10000)) ^ 4 < 3 := by
    calc
      (Real.exp ((3 : ℝ) / 10000)) ^ 4 =
          Real.exp ((3 : ℝ) / 10000 + 3 / 10000 +
            3 / 10000 + 3 / 10000) := by
        simp only [Real.exp_add]
        ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      _ < 3 := Real.exp_one_lt_three
  by_contra h
  have ht : (3 : ℝ) / 2 < Real.exp ((3 : ℝ) / 10000) :=
    lt_of_not_ge h
  nlinarith [
    sq_nonneg (Real.exp ((3 : ℝ) / 10000) - (3 : ℝ) / 2),
    sq_nonneg ((Real.exp ((3 : ℝ) / 10000)) ^ 2 - (9 : ℝ) / 4)]

private lemma tiny_variance_exp_third (v : ℝ)
    (hv : 0 < v) (hv' : v ≤ 1 / 1000000) :
    Real.exp (Real.log v / 3) ≤ (1 : ℝ) / 100 := by
  have hcube : (Real.exp (Real.log v / 3)) ^ 3 = v := by
    calc
      (Real.exp (Real.log v / 3)) ^ 3 =
          Real.exp (Real.log v / 3 + Real.log v / 3 +
            Real.log v / 3) := by
        simp only [Real.exp_add]
        ring
      _ = Real.exp (Real.log v) := by
        congr 1
        ring
      _ = v := Real.exp_log hv
  have hn : 0 ≤ Real.exp (Real.log v / 3) :=
    (Real.exp_pos _).le
  have hs := sq_nonneg (Real.exp (Real.log v / 3) - (1 : ℝ) / 100)
  have hm := mul_nonneg hn hs
  nlinarith

private lemma tiny_variance_prefactor (v : ℝ)
    (hv : 0 < v) (hv' : v ≤ 1 / 1000000) :
    Real.exp ((3 - Real.log v) / 10000) * Real.sqrt v ≤
      (3 : ℝ) / 200 := by
  have hvone : v ≤ 1 := le_trans hv' (by norm_num)
  have hlog : Real.log v ≤ 0 := Real.log_nonpos hv.le hvone
  have he :
      Real.exp (((1 : ℝ) / 2 - 1 / 10000) * Real.log v) ≤
        (1 : ℝ) / 100 := by
    calc
      Real.exp (((1 : ℝ) / 2 - 1 / 10000) * Real.log v) ≤
          Real.exp (Real.log v / 3) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ (1 : ℝ) / 100 := tiny_variance_exp_third v hv hv'
  have hsqrt : Real.sqrt v = Real.exp (Real.log v / 2) := by
    have heq : (Real.exp (Real.log v / 2)) ^ 2 = v := by
      calc
        (Real.exp (Real.log v / 2)) ^ 2 =
            Real.exp (Real.log v / 2 + Real.log v / 2) := by
          simp only [Real.exp_add, pow_two]
        _ = Real.exp (Real.log v) := by
          congr 1
          ring
        _ = v := Real.exp_log hv
    have hs := Real.sq_sqrt hv.le
    have hp :
        (Real.sqrt v - Real.exp (Real.log v / 2)) *
          (Real.sqrt v + Real.exp (Real.log v / 2)) = 0 := by
      nlinarith only [heq, hs]
    have hsum : 0 < Real.sqrt v + Real.exp (Real.log v / 2) :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg v) (Real.exp_pos _)
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hp).resolve_right (ne_of_gt hsum))
  calc
    Real.exp ((3 - Real.log v) / 10000) * Real.sqrt v =
        Real.exp ((3 : ℝ) / 10000) *
          Real.exp (((1 : ℝ) / 2 - 1 / 10000) * Real.log v) := by
      rw [hsqrt, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ ((3 : ℝ) / 2) * ((1 : ℝ) / 100) :=
      mul_le_mul tiny_variance_exp_small he
        (Real.exp_pos _).le (by norm_num)
    _ = (3 : ℝ) / 200 := by norm_num

private lemma tiny_variance_gaussian_majorant (a b : ℝ) (ha : 0 < a) :
    (∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-a * (x - b) ^ 2)) ≤
      Real.sqrt (Real.pi / a) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) := by
    exact integrable_exp_neg_mul_sq ha
  have hit : Integrable (fun x : ℝ => Real.exp (-a * (x - b) ^ 2)) :=
    Integrable.comp_sub_right hi b
  calc
    (∫ x in Set.Icc (-1 : ℝ) 1, Real.exp (-a * (x - b) ^ 2)) ≤
        ∫ x : ℝ, Real.exp (-a * (x - b) ^ 2) :=
      setIntegral_le_integral hit
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    _ = ∫ x : ℝ, Real.exp (-a * x ^ 2) :=
      integral_sub_right_eq_self (μ := volume)
        (fun x : ℝ => Real.exp (-a * x ^ 2)) b
    _ = Real.sqrt (Real.pi / a) := by
      exact integral_gaussian a

private lemma tiny_variance_gaussian_bound (b v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Icc (-1 : ℝ) 1,
      Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2)) ≤
        120 * Real.sqrt v := by
  have hc : Real.sqrt (Real.pi * 10000 / 3) ≤ 120 := by
    have hn : 0 ≤ Real.pi * 10000 / 3 := by positivity
    have hs := Real.sq_sqrt hn
    have hp := Real.pi_lt_four
    nlinarith [sq_nonneg (Real.sqrt (Real.pi * 10000 / 3) - 120)]
  have ha : 0 < (3 : ℝ) / (10000 * v) := by positivity
  calc
    (∫ x in Set.Icc (-1 : ℝ) 1,
        Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2)) ≤
        Real.sqrt (Real.pi / (3 / (10000 * v))) :=
      tiny_variance_gaussian_majorant (3 / (10000 * v)) b ha
    _ = Real.sqrt (Real.pi * 10000 / 3) * Real.sqrt v := by
      have hr :
          Real.pi / (3 / (10000 * v)) =
            (Real.pi * 10000 / 3) * v := by
        field_simp [ne_of_gt hv]
      rw [hr, Real.sqrt_mul (by positivity : 0 ≤ Real.pi * 10000 / 3)]
    _ ≤ 120 * Real.sqrt v :=
      mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg v)

theorem tiny_variance (b v : ℝ) (hv : 0 < v) (hv' : v ≤ 1/1000000) :
    (∫ x in Set.Icc (-1:ℝ) 1, Real.exp ((3*x^2 - 3*(x-b)^2/v - Real.log v)/10000)) ≤ 2 := by
  have hf : Continuous (fun x : ℝ =>
      Real.exp ((3 * x ^ 2 - 3 * (x - b) ^ 2 / v - Real.log v) / 10000)) := by
    fun_prop
  have hg : Continuous (fun x : ℝ =>
      Real.exp ((3 - Real.log v) / 10000) *
        Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2)) := by
    fun_prop
  have hpoint : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Real.exp ((3 * x ^ 2 - 3 * (x - b) ^ 2 / v - Real.log v) / 10000) ≤
        Real.exp ((3 - Real.log v) / 10000) *
          Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2) := by
    intro x hx
    have hx2 : x ^ 2 ≤ 1 := by
      have hm : 0 ≤ (1 - x) * (1 + x) :=
        mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1])
      nlinarith
    calc
      Real.exp ((3 * x ^ 2 - 3 * (x - b) ^ 2 / v - Real.log v) / 10000) ≤
          Real.exp ((3 - 3 * (x - b) ^ 2 / v - Real.log v) / 10000) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = Real.exp ((3 - Real.log v) / 10000) *
          Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [ne_of_gt hv]
        ring
  calc
    (∫ x in Set.Icc (-1 : ℝ) 1,
        Real.exp ((3 * x ^ 2 - 3 * (x - b) ^ 2 / v - Real.log v) / 10000)) ≤
        ∫ x in Set.Icc (-1 : ℝ) 1,
          Real.exp ((3 - Real.log v) / 10000) *
            Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2) := by
      apply integral_mono_ae hf.continuousOn.integrableOn_Icc
        hg.continuousOn.integrableOn_Icc
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact hpoint x hx
    _ = Real.exp ((3 - Real.log v) / 10000) *
        (∫ x in Set.Icc (-1 : ℝ) 1,
          Real.exp (-(3 / (10000 * v)) * (x - b) ^ 2)) := by
      rw [integral_const_mul]
    _ ≤ Real.exp ((3 - Real.log v) / 10000) * (120 * Real.sqrt v) :=
      mul_le_mul_of_nonneg_left (tiny_variance_gaussian_bound b v hv)
        (Real.exp_pos _).le
    _ = 120 * (Real.exp ((3 - Real.log v) / 10000) * Real.sqrt v) := by
      ring
    _ ≤ 120 * ((3 : ℝ) / 200) :=
      mul_le_mul_of_nonneg_left (tiny_variance_prefactor v hv hv') (by norm_num)
    _ ≤ 2 := by norm_num

theorem scalar_test : ScalarTest := by
  intro b v hv
  rcases le_total v (1/1000000) with ht | ht
  · exact tiny_variance b v hv ht
  rcases le_total v (6/10000) with hm | hm
  · exact medium_bound b v ht hm
  exact large_variance b v hm (drift_log v hm)

theorem event_delta {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) :
    deltaMatrix (eventMatrix A) ≤ 10000 * Real.log (1/(Face.μ n).real A) :=
  conditional_delta scalar_test hA hp

end Midpoint
