-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

private lemma even_point_weight_nonneg {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - t ^ 2 := by
  have h : 0 ≤ (1 - t) * (1 + t) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1])
  nlinarith

private lemma even_point_weight_pos {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) : 0 < 1 - t ^ 2 := by
  have h : 0 < (1 - t) * (1 + t) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

private lemma even_point_integrableOn_of_bound {f : ℝ → ℝ}
    (hf : Measurable f) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ C) :
    IntegrableOn f (Icc (0 : ℝ) 1) := by
  change Integrable f (volume.restrict (Icc (0 : ℝ) 1))
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Real.norm_eq_abs] using hC t ht

private lemma even_point_integrability {d : ℝ → ℝ}
    (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1) :
    IntegrableOn d (Icc (0 : ℝ) 1) ∧
    IntegrableOn (fun t => t * d t) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (fun t => (1 - t) * d t) (Icc (0 : ℝ) 1) ∧
    IntegrableOn (fun t => (1 - t ^ 2) * d t ^ 2) (Icc (0 : ℝ) 1) := by
  have hd2 (t : ℝ) : d t ^ 2 ≤ 1 := by
    have hdl := (abs_le.mp (hb t)).1
    have hdu := (abs_le.mp (hb t)).2
    have hp : 0 ≤ (1 - d t) * (1 + d t) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact even_point_integrableOn_of_bound hd (fun t _ => hb t)
  · refine even_point_integrableOn_of_bound (C := 1) ?_ ?_
    · fun_prop
    · intro t ht
      rw [abs_mul, abs_of_nonneg ht.1]
      calc
        t * |d t| ≤ t * 1 := mul_le_mul_of_nonneg_left (hb t) ht.1
        _ ≤ 1 := by simpa using ht.2
  · refine even_point_integrableOn_of_bound (C := 1) ?_ ?_
    · fun_prop
    · intro t ht
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      rw [abs_mul, abs_of_nonneg ht1]
      calc
        (1 - t) * |d t| ≤ (1 - t) * 1 :=
          mul_le_mul_of_nonneg_left (hb t) ht1
        _ ≤ 1 := by linarith [ht.1]
  · refine even_point_integrableOn_of_bound (C := 1) ?_ ?_
    · fun_prop
    · intro t ht
      rw [abs_of_nonneg
        (mul_nonneg (even_point_weight_nonneg ht) (sq_nonneg (d t)))]
      calc
        (1 - t ^ 2) * d t ^ 2 ≤ 1 * d t ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t])
            (sq_nonneg (d t))
        _ ≤ 1 := by simpa using hd2 t

private lemma even_point_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable f volume a b := by
  constructor
  · exact hf.mono_set (fun t ht =>
      ⟨le_trans ha (le_of_lt ht.1), le_trans ht.2 hb⟩)
  · simp [Ioc_eq_empty_of_le hab]

private lemma even_point_Icc_interval (f : ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

private lemma even_point_left_integrable {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ 2 / (1 - t ^ 2)) volume 0 x := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 2 / (1 - t ^ 2))
      (uIcc (0 : ℝ) x) := by
    rw [uIcc_of_le hx]
    refine (continuousOn_id.pow 2).div
      (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
    intro t ht
    exact ne_of_gt
      (even_point_weight_pos ht.1 (lt_of_le_of_lt ht.2 hx'))
  exact hc.intervalIntegrable

private lemma even_point_right_integrable {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) :
    IntervalIntegrable (fun t : ℝ => (1 - t) / (1 + t)) volume x 1 := by
  have hc : ContinuousOn (fun t : ℝ => (1 - t) / (1 + t))
      (uIcc x (1 : ℝ)) := by
    rw [uIcc_of_le (le_of_lt hx')]
    refine (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    have ht0 : 0 ≤ t := le_trans hx ht.1
    linarith
  exact hc.intervalIntegrable

private lemma even_point_left_deriv {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt
      (fun u : ℝ => -u + (Real.log (1 + u) - Real.log (1 - u)) / 2)
      (t ^ 2 / (1 - t ^ 2)) t := by
  have hp : 1 + t ≠ 0 := by linarith
  have hm : 1 - t ≠ 0 := by linarith
  have hw : 1 - t ^ 2 ≠ 0 :=
    ne_of_gt (even_point_weight_pos ht ht')
  have hplus : HasDerivAt (fun u : ℝ => Real.log (1 + u))
      (1 / (1 + t)) t := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log hp)
  have hminus : HasDerivAt (fun u : ℝ => Real.log (1 - u))
      ((-1) / (1 - t)) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log hm)
  convert (hasDerivAt_id t).neg.add
    ((hplus.sub hminus).div_const 2) using 1 <;>
    (try funext u) <;>
    (try simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq])
  field_simp [hp, hm, hw]
  ring

private lemma even_point_right_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ => -u + 2 * Real.log (1 + u))
      ((1 - t) / (1 + t)) t := by
  have hp : 1 + t ≠ 0 := by linarith
  have hplus : HasDerivAt (fun u : ℝ => Real.log (1 + u))
      (1 / (1 + t)) t := by
    simpa only [Pi.add_apply, id_eq, zero_add] using
      (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log hp)
  convert (hasDerivAt_id t).neg.add (hplus.const_mul 2) using 1 <;>
    (try funext u) <;>
    (try simp only [Pi.add_apply, Pi.neg_apply, id_eq])
  field_simp [hp]
  ring

private lemma even_point_left_integral {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in (0 : ℝ)..x, t ^ 2 / (1 - t ^ 2)) =
      -x + (Real.log (1 + x) - Real.log (1 - x)) / 2 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt
        (fun u : ℝ => -u + (Real.log (1 + u) - Real.log (1 - u)) / 2)
        (t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    exact even_point_left_deriv ht.1 (lt_of_le_of_lt ht.2 hx')
  simpa using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (even_point_left_integrable hx hx'))

private lemma even_point_right_integral {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in x..(1 : ℝ), (1 - t) / (1 + t)) =
      x - 1 + 2 * Real.log 2 - 2 * Real.log (1 + x) := by
  have hderiv : ∀ t ∈ uIcc x (1 : ℝ),
      HasDerivAt (fun u : ℝ => -u + 2 * Real.log (1 + u))
        ((1 - t) / (1 + t)) t := by
    intro t ht
    rw [uIcc_of_le (le_of_lt hx')] at ht
    exact even_point_right_deriv (le_trans hx ht.1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (even_point_right_integrable hx hx')
  calc
    (∫ t in x..(1 : ℝ), (1 - t) / (1 + t)) =
        (-1 + 2 * Real.log (1 + (1 : ℝ))) -
          (-x + 2 * Real.log (1 + x)) := hFTC
    _ = x - 1 + 2 * Real.log 2 - 2 * Real.log (1 + x) := by
      norm_num; ring

private lemma even_point_kernel_mass {x : ℝ}
    (hx : 0 ≤ x) (hx' : x < 1) :
    (∫ t in (0 : ℝ)..x, t ^ 2 / (1 - t ^ 2)) +
        (∫ t in x..(1 : ℝ), (1 - t) / (1 + t)) =
      Real.log 4 - 1 - 3 / 2 * Real.log (1 + x) -
        Real.log (1 - x) / 2 := by
  rw [even_point_left_integral hx hx', even_point_right_integral hx hx']
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  rw [h4]
  ring

private lemma even_point_young (w a b r : ℝ) (hw : 0 < w) :
    2 * r * (a * b) ≤ r ^ 2 * (w * b ^ 2) + a ^ 2 / w := by
  have hnonneg : 0 ≤ (r * w * b - a) ^ 2 / w :=
    div_nonneg (sq_nonneg _) (le_of_lt hw)
  have hidentity :
      (r * w * b - a) ^ 2 / w =
        r ^ 2 * (w * b ^ 2) + a ^ 2 / w - 2 * r * (a * b) := by
    field_simp [ne_of_gt hw]; ring
  rw [hidentity] at hnonneg
  linarith

private lemma even_point_young_right (r b : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (-2 * r) * ((1 - t) * b) ≤
      r ^ 2 * ((1 - t ^ 2) * b ^ 2) + (1 - t) / (1 + t) := by
  rcases lt_or_eq_of_le ht' with hlt | heq
  · have hw := even_point_weight_pos ht hlt
    have hp : 1 + t ≠ 0 := by linarith
    have hrat : (1 - t) ^ 2 / (1 - t ^ 2) =
        (1 - t) / (1 + t) := by
      field_simp [ne_of_gt hw, hp]; ring
    have h := even_point_young (1 - t ^ 2) (1 - t) b (-r) hw
    rw [hrat] at h
    nlinarith only [h]
  · subst t
    norm_num

private lemma even_point_quadratic {d : ℝ → ℝ}
    (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (r : ℝ) :
    2 * r *
        ((∫ t in Icc 0 x, d t) -
          (∫ t in Icc (0 : ℝ) 1, (1 - t) * d t)) ≤
      r ^ 2 * (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2) +
        ((∫ t in (0 : ℝ)..x, t ^ 2 / (1 - t ^ 2)) +
          (∫ t in x..(1 : ℝ), (1 - t) / (1 + t))) := by
  rcases even_point_integrability hd hb with ⟨hdI, htdI, hsI, heI⟩
  have hx1 : x ≤ 1 := le_of_lt hx'
  have hd0x : IntervalIntegrable d volume 0 x :=
    even_point_intervalIntegrable hdI (by norm_num) hx hx1
  have htd0x : IntervalIntegrable (fun t => t * d t) volume 0 x :=
    even_point_intervalIntegrable htdI (by norm_num) hx hx1
  have hs0x : IntervalIntegrable (fun t => (1 - t) * d t) volume 0 x :=
    even_point_intervalIntegrable hsI (by norm_num) hx hx1
  have hsx1 : IntervalIntegrable (fun t => (1 - t) * d t) volume x 1 :=
    even_point_intervalIntegrable hsI hx hx1 le_rfl
  have he0x : IntervalIntegrable (fun t => (1 - t ^ 2) * d t ^ 2)
      volume 0 x :=
    even_point_intervalIntegrable heI (by norm_num) hx hx1
  have hex1 : IntervalIntegrable (fun t => (1 - t ^ 2) * d t ^ 2)
      volume x 1 :=
    even_point_intervalIntegrable heI hx hx1 le_rfl
  have hkl := even_point_left_integrable hx hx'
  have hkr := even_point_right_integrable hx hx'
  have hL :
      (∫ t in (0 : ℝ)..x, (2 * r) * (t * d t)) ≤
        ∫ t in (0 : ℝ)..x,
          r ^ 2 * ((1 - t ^ 2) * d t ^ 2) + t ^ 2 / (1 - t ^ 2) := by
    apply intervalIntegral.integral_mono_on hx
      (htd0x.const_mul (2 * r)) ((he0x.const_mul (r ^ 2)).add hkl)
    intro t ht
    exact even_point_young (1 - t ^ 2) t (d t) r
      (even_point_weight_pos ht.1 (lt_of_le_of_lt ht.2 hx'))
  have hR :
      (∫ t in x..(1 : ℝ), (-2 * r) * ((1 - t) * d t)) ≤
        ∫ t in x..(1 : ℝ),
          r ^ 2 * ((1 - t ^ 2) * d t ^ 2) + (1 - t) / (1 + t) := by
    apply intervalIntegral.integral_mono_on hx1
      (hsx1.const_mul (-2 * r)) ((hex1.const_mul (r ^ 2)).add hkr)
    intro t ht
    exact even_point_young_right r (d t) (le_trans hx ht.1) ht.2
  simp only [intervalIntegral.integral_add (he0x.const_mul (r ^ 2)) hkl,
    intervalIntegral.integral_const_mul] at hL
  simp only [intervalIntegral.integral_add (hex1.const_mul (r ^ 2)) hkr,
    intervalIntegral.integral_const_mul] at hR
  have hsplit_s :
      (∫ t in (0 : ℝ)..x, (1 - t) * d t) +
          (∫ t in x..(1 : ℝ), (1 - t) * d t) =
        ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t) * d t :=
    intervalIntegral.integral_add_adjacent_intervals hs0x hsx1
  have htd_eq :
      (∫ t in (0 : ℝ)..x, t * d t) =
        (∫ t in (0 : ℝ)..x, d t) -
          (∫ t in (0 : ℝ)..x, (1 - t) * d t) := by
    have hf : (fun t : ℝ => t * d t) =
        (fun t => d t - (1 - t) * d t) := by
      funext t
      ring
    rw [hf]
    exact intervalIntegral.integral_sub hd0x hs0x
  have hcenter :
      ((∫ t in Icc 0 x, d t) -
          (∫ t in Icc (0 : ℝ) 1, (1 - t) * d t)) =
        (∫ t in (0 : ℝ)..x, t * d t) -
          (∫ t in x..(1 : ℝ), (1 - t) * d t) := by
    rw [even_point_Icc_interval d hx,
      even_point_Icc_interval (fun t : ℝ => (1 - t) * d t)
        (a := 0) (b := 1) (by norm_num)]
    linarith [hsplit_s, htd_eq]
  have henergy :
      (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * d t ^ 2) =
        (∫ t in (0 : ℝ)..x, (1 - t ^ 2) * d t ^ 2) +
          (∫ t in x..(1 : ℝ), (1 - t ^ 2) * d t ^ 2) := by
    rw [even_point_Icc_interval (fun t : ℝ => (1 - t ^ 2) * d t ^ 2)
      (a := 0) (b := 1) (by norm_num)]
    exact (intervalIntegral.integral_add_adjacent_intervals he0x hex1).symm
  rw [hcenter, henergy]
  nlinarith only [hL, hR]

private lemma even_point_square_of_quadratic (A E C : ℝ)
    (hE : 0 ≤ E)
    (h : ∀ r : ℝ, 2 * r * A ≤ r ^ 2 * E + C) :
    A ^ 2 ≤ C * E := by
  by_cases hE0 : E = 0
  · have hA0 : A = 0 := by
      by_contra hA
      have hh := h ((C + 1) / (2 * A))
      have hc : 2 * ((C + 1) / (2 * A)) * A = C + 1 := by
        field_simp [hA]
      rw [hc, hE0] at hh
      nlinarith
    simp [hA0, hE0]
  · have hh := mul_le_mul_of_nonneg_right (h (A / E)) hE
    have he1 : (2 * (A / E) * A) * E = 2 * A ^ 2 := by
      field_simp [hE0]
    have he2 : ((A / E) ^ 2 * E + C) * E = A ^ 2 + C * E := by
      field_simp [hE0]
    rw [he1, he2] at hh
    nlinarith

theorem even_point {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ((∫ t in Icc 0 x, d t) - (∫ t in Icc (0:ℝ) 1, (1-t)*d t))^2 ≤
      (Real.log 4 - 1 - 3/2 * Real.log (1+x) - Real.log (1-x)/2) * (∫ t in Icc (0:ℝ) 1, (1-t^2) * d t ^ 2) := by
  rw [← even_point_kernel_mass hx hx']
  apply even_point_square_of_quadratic
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (even_point_weight_nonneg ht) (sq_nonneg (d t))
  · intro r
    exact even_point_quadratic hd hb hx hx' r

end Midpoint
