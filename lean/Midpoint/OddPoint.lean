-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LogCeiling

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

private lemma odd_point_reciprocal_integral {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in Icc (0 : ℝ) x, 1 / (1 - t ^ 2)) =
      (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  have hpos : ∀ t ∈ uIcc (0 : ℝ) x, 0 < 1 - t ^ 2 := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hp : 0 < 1 + t := by linarith [ht.1]
    nlinarith [mul_pos hm hp]
  have hderiv :
      ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt
          (fun s : ℝ => (Real.log (1 + s) - Real.log (1 - s)) / 2)
          (1 / (1 - t ^ 2)) t := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) x := by
      simpa only [uIcc_of_le hx] using ht
    have hp : 0 < 1 + t := by linarith [ht'.1]
    have hm : 0 < 1 - t := by linarith [ht'.2]
    have hdp :
        HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
          (ne_of_gt hp))
    have hdm :
        HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log
          (ne_of_gt hm))
    convert (hdp.sub hdm).div_const (2 : ℝ) using 1
    field_simp [ne_of_gt hp, ne_of_gt hm, ne_of_gt (hpos t ht)]
    ring
  have hcont :
      ContinuousOn (fun t : ℝ => 1 / (1 - t ^ 2)) (uIcc (0 : ℝ) x) := by
    exact continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2))
      (fun t ht => ne_of_gt (hpos t ht))
  have hi :
      (∫ t in (0 : ℝ)..x, 1 / (1 - t ^ 2)) =
        (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
    simpa using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact hi

private lemma odd_point_energy_nonneg (d : ℝ → ℝ) :
    0 ≤ ∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2 := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hw : 0 ≤ 1 - t ^ 2 := by
    have hp : 0 ≤ 1 + t := by linarith [ht.1]
    have hm : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith [mul_nonneg hm hp]
  exact mul_nonneg hw (sq_nonneg (d t))

private lemma odd_point_quadratic_bound {A D E : ℝ} (hA : 0 ≤ A)
    (hq : ∀ r : ℝ, 0 ≤ E - 2 * r * D + r ^ 2 * A) :
    D ^ 2 ≤ A * E := by
  by_cases hAz : A = 0
  · have hDz : D = 0 := by
      by_contra hDz
      have h := hq ((E + 1) / (2 * D))
      have heq :
          E - 2 * ((E + 1) / (2 * D)) * D +
            ((E + 1) / (2 * D)) ^ 2 * A = -1 := by
        rw [hAz]
        field_simp [hDz]; ring
      rw [heq] at h
      linarith
    simp [hAz, hDz]
  · have h := mul_nonneg hA (hq (D / A))
    have heq :
        A * (E - 2 * (D / A) * D + (D / A) ^ 2 * A) =
          A * E - D ^ 2 := by
      field_simp [hAz]; ring
    rw [heq] at h
    linarith

private lemma odd_point_weighted_cauchy_pos
    {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    (∫ t in Icc 0 x, d t) ^ 2 ≤
      (∫ t in Icc (0 : ℝ) x, 1 / (1 - t ^ 2)) *
        (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2) := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) x)) :=
    ⟨by simp [Real.volume_Icc]⟩
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hwpos : ∀ t ∈ Icc (0 : ℝ) x, 0 < 1 - t ^ 2 := by
    intro t ht
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hp : 0 < 1 + t := by linarith [ht.1]
    nlinarith [mul_pos hm hp]
  have hw1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - t ^ 2 := by
    intro t ht
    have hm : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hp : 0 ≤ 1 + t := by linarith [ht.1]
    nlinarith [mul_nonneg hm hp]
  have hid : IntegrableOn d (Icc (0 : ℝ) x) := by
    apply Integrable.of_bound hd.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun t => by
      simpa only [Real.norm_eq_abs] using hb t)
  have hemeas : Measurable (fun t : ℝ => (1 - t ^ 2) * d t ^ 2) := by
    fun_prop
  have heI :
      IntegrableOn (fun t : ℝ => (1 - t ^ 2) * d t ^ 2) (Icc (0 : ℝ) 1) := by
    apply Integrable.of_bound hemeas.aestronglyMeasurable 1
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hw1 t ht) (sq_nonneg (d t)))]
    have hdlo := (abs_le.mp (hb t)).1
    have hdhi := (abs_le.mp (hb t)).2
    have hds : d t ^ 2 ≤ 1 := by
      have hp : 0 ≤ 1 + d t := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hdhi) hp]
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg (d t))]
  have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hx'.le⟩
  have heIx :
      IntegrableOn (fun t : ℝ => (1 - t ^ 2) * d t ^ 2) (Icc (0 : ℝ) x) :=
    heI.mono_set hsub
  have hreccont :
      ContinuousOn (fun t : ℝ => 1 / (1 - t ^ 2)) (Icc (0 : ℝ) x) := by
    exact continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2))
      (fun t ht => ne_of_gt (hwpos t ht))
  have hrec :
      IntegrableOn (fun t : ℝ => 1 / (1 - t ^ 2)) (Icc (0 : ℝ) x) :=
    hreccont.integrableOn_Icc
  have hA : 0 ≤ ∫ t in Icc (0 : ℝ) x, 1 / (1 - t ^ 2) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (one_div_pos.mpr (hwpos t ht)).le
  have hc :
      (∫ t in Icc (0 : ℝ) x, d t) ^ 2 ≤
        (∫ t in Icc (0 : ℝ) x, 1 / (1 - t ^ 2)) *
          (∫ t in Icc (0 : ℝ) x, (1 - t ^ 2) * d t ^ 2) := by
    apply odd_point_quadratic_bound hA
    intro r
    have hn :
        0 ≤ ∫ t in Icc (0 : ℝ) x,
          ((1 - t ^ 2) * d t ^ 2 - (2 * r) * d t +
            r ^ 2 * (1 / (1 - t ^ 2))) := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hw := hwpos t ht
      have heq :
          (1 - t ^ 2) * d t ^ 2 - (2 * r) * d t +
              r ^ 2 * (1 / (1 - t ^ 2)) =
            (1 - t ^ 2) * (d t - r / (1 - t ^ 2)) ^ 2 := by
        field_simp [ne_of_gt hw]; ring
      rw [heq]
      exact mul_nonneg hw.le (sq_nonneg _)
    calc
      0 ≤ ∫ t in Icc (0 : ℝ) x,
          ((1 - t ^ 2) * d t ^ 2 - (2 * r) * d t +
            r ^ 2 * (1 / (1 - t ^ 2))) := hn
      _ = (∫ t in Icc (0 : ℝ) x,
              ((1 - t ^ 2) * d t ^ 2 - (2 * r) * d t)) +
            ∫ t in Icc (0 : ℝ) x, r ^ 2 * (1 / (1 - t ^ 2)) := by
        exact integral_add
          (heIx.sub (hid.const_mul (2 * r))) (hrec.const_mul (r ^ 2))
      _ = ((∫ t in Icc (0 : ℝ) x, (1 - t ^ 2) * d t ^ 2) -
              ∫ t in Icc (0 : ℝ) x, (2 * r) * d t) +
            ∫ t in Icc (0 : ℝ) x, r ^ 2 * (1 / (1 - t ^ 2)) := by
        congr 1
        exact integral_sub heIx (hid.const_mul (2 * r))
      _ = _ := by
        rw [integral_const_mul, integral_const_mul]
  have henergy :
      (∫ t in Icc (0 : ℝ) x, (1 - t ^ 2) * d t ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2 := by
    apply setIntegral_mono_set heI
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (hw1 t ht) (sq_nonneg (d t))
    · exact Filter.Eventually.of_forall hsub
  exact hc.trans (mul_le_mul_of_nonneg_left henergy hA)

private lemma odd_point_weighted_cauchy
    {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in Icc 0 x, d t) ^ 2 ≤
      (∫ t in Icc (0 : ℝ) x, 1 / (1 - t ^ 2)) *
        (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2) := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    simp
  · exact odd_point_weighted_cauchy_pos hd hb hpos hx'

theorem odd_point {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in Icc 0 x, d t)^2 ≤
       ((7/10 - Real.log (1-x))/2) * (∫ t in Icc (0:ℝ) 1, (1-t^2) * d t ^ 2) := by
  have hcauchy := odd_point_weighted_cauchy hd hb hx hx'
  rw [odd_point_reciprocal_integral hx hx'] at hcauchy
  have hlog : Real.log (1 + x) ≤ (7 : ℝ) / 10 := by
    have hp : 0 < 1 + x := by linarith
    have hle : 1 + x ≤ (2 : ℝ) := by linarith
    have hmono : Real.log (1 + x) ≤ Real.log 2 :=
      Real.log_le_log hp hle
    have hnum : Real.log 2 < (7 : ℝ) / 10 := by
      linarith [Real.log_two_lt_d9]
    exact hmono.trans hnum.le
  refine hcauchy.trans ?_
  apply mul_le_mul_of_nonneg_right ?_ (odd_point_energy_nonneg d)
  linarith

end Midpoint
