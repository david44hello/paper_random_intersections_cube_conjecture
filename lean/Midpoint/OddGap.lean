-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

private lemma odd_gap_integrable_bounded {f : ℝ → ℝ}
    (hf : Measurable f) {a b C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) :
    IntegrableOn f (Icc a b) := by
  have hc : IntegrableOn (fun _ : ℝ => C) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  exact hc.mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

private lemma odd_gap_sq_le_one {u : ℝ} (hu : |u| ≤ 1) :
    u ^ 2 ≤ 1 := by
  have hu' := abs_le.mp hu
  have hprod : 0 ≤ (1 - u) * (1 + u) :=
    mul_nonneg (by linarith [hu'.2]) (by linarith [hu'.1])
  nlinarith only [hprod]

private lemma odd_gap_pointwise {d : ℝ → ℝ}
    (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ t in Icc (0 : ℝ) x, d t) ^ 2 ≤
      x * ∫ t in Icc (0 : ℝ) x, d t ^ 2 := by
  by_cases hxzero : x = 0
  · subst x
    simp
  have hxpos : 0 < x := by
    rcases lt_or_eq_of_le hx with hpos | heq
    · exact hpos
    · exact (hxzero heq.symm).elim
  have hi : IntegrableOn d (Icc (0 : ℝ) x) :=
    odd_gap_integrable_bounded hd (C := 1) (fun t => by
      simpa only [Real.norm_eq_abs] using hb t)
  have hd2 : Measurable (fun t => d t ^ 2) := by
    fun_prop
  have hi2 : IntegrableOn (fun t => d t ^ 2) (Icc (0 : ℝ) x) :=
    odd_gap_integrable_bounded hd2 (C := 1) (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact odd_gap_sq_le_one (hb t))
  let A : ℝ := ∫ t in Icc (0 : ℝ) x, d t
  let B : ℝ := ∫ t in Icc (0 : ℝ) x, d t ^ 2
  have hc : IntegrableOn (fun _ : ℝ => A ^ 2) (Icc (0 : ℝ) x) :=
    continuousOn_const.integrableOn_Icc
  have hconst :
      (∫ _t in Icc (0 : ℝ) x, A ^ 2) = x * A ^ 2 := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hx, smul_eq_mul]
  have hlin :
      IntegrableOn
        (fun t => x ^ 2 * d t ^ 2 - (2 * x * A) * d t)
        (Icc (0 : ℝ) x) :=
    (hi2.const_mul (x ^ 2)).sub (hi.const_mul (2 * x * A))
  have hexpand :
      (∫ t in Icc (0 : ℝ) x, (x * d t - A) ^ 2) =
        x ^ 2 * B - x * A ^ 2 := by
    calc
      (∫ t in Icc (0 : ℝ) x, (x * d t - A) ^ 2) =
          ∫ t in Icc (0 : ℝ) x,
            (x ^ 2 * d t ^ 2 - (2 * x * A) * d t) + A ^ 2 := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by ring)
      _ = (x ^ 2 * B - (2 * x * A) * A) + x * A ^ 2 := by
        rw [integral_add hlin hc,
          integral_sub (hi2.const_mul (x ^ 2)) (hi.const_mul (2 * x * A)),
          integral_const_mul, integral_const_mul, hconst]
      _ = x ^ 2 * B - x * A ^ 2 := by ring
  have hnonneg : 0 ≤ x ^ 2 * B - x * A ^ 2 := by
    rw [← hexpand]
    exact integral_nonneg (fun t => sq_nonneg (x * d t - A))
  change A ^ 2 ≤ x * B
  have hcancel : x * A ^ 2 ≤ x * (x * B) := by
    nlinarith only [hnonneg]
  by_contra h
  have hlt : 0 < A ^ 2 - x * B :=
    sub_pos.mpr (lt_of_not_ge h)
  have hprod : 0 < x * (A ^ 2 - x * B) := mul_pos hxpos hlt
  nlinarith only [hcancel, hprod]

private lemma odd_gap_triangle_integral {f : ℝ → ℝ}
    (hf : Measurable f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_le : ∀ t, f t ≤ 1) :
    IntegrableOn
        (fun x => x * ∫ t in Icc (0 : ℝ) x, f t)
        (Icc (0 : ℝ) 1) ∧
      (∫ x in Icc (0 : ℝ) 1, x * ∫ t in Icc (0 : ℝ) x, f t) =
        (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * f t) / 2 := by
  classical
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let k : ℝ → ℝ → ℝ :=
    fun x t => if x ∈ Icc (0 : ℝ) 1 ∧ t ≤ x then x * f t else 0
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hk_meas : Measurable (Function.uncurry k) := by
    change Measurable (fun p : ℝ × ℝ =>
      if p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1 then p.1 * f p.2 else 0)
    exact Measurable.ite
      ((measurableSet_Icc.preimage measurable_fst).inter
        (measurableSet_le measurable_snd measurable_fst))
      (measurable_fst.mul (hf.comp measurable_snd))
      measurable_const
  have hk : Integrable (Function.uncurry k) (μ.prod μ) := by
    refine (integrable_const (1 : ℝ)).mono' hk_meas.aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro p
    change
      ‖(if p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ≤ p.1 then
        p.1 * f p.2 else 0)‖ ≤ 1
    split_ifs with hp
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp.1.1 (hf_nonneg p.2))]
      calc
        p.1 * f p.2 ≤ p.1 * 1 :=
          mul_le_mul_of_nonneg_left (hf_le p.2) hp.1.1
        _ ≤ 1 := by simpa using hp.1.2
    · norm_num
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hleft : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ t, k x t ∂μ) = x * ∫ t in Icc (0 : ℝ) x, f t := by
    intro x hx
    have hkx :
        (fun t => k x t) = (Iic x).indicator (fun t => x * f t) := by
      funext t
      simp only [k, hx, true_and, Set.indicator_apply, mem_Iic]
    have hi : Icc (0 : ℝ) 1 ∩ Iic x = Icc 0 x := by
      ext t
      simp only [mem_inter_iff, mem_Icc, mem_Iic]
      constructor
      · rintro ⟨⟨ht0, ht1⟩, htx⟩
        exact ⟨ht0, htx⟩
      · rintro ⟨ht0, htx⟩
        exact ⟨⟨ht0, htx.trans hx.2⟩, htx⟩
    change (∫ t in Icc (0 : ℝ) 1, k x t) = _
    rw [hkx, setIntegral_indicator measurableSet_Iic]
    simp only [hi, integral_const_mul]
  have hright : ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ x, k x t ∂μ) = (1 - t ^ 2) * f t / 2 := by
    intro t ht
    have hkt :
        (fun x => k x t) = (Icc t 1).indicator (fun x => x * f t) := by
      funext x
      have hc :
          (x ∈ Icc (0 : ℝ) 1 ∧ t ≤ x) ↔ x ∈ Icc t 1 := by
        constructor
        · rintro ⟨⟨hx0, hx1⟩, htx⟩
          exact ⟨htx, hx1⟩
        · rintro ⟨htx, hx1⟩
          exact ⟨⟨ht.1.trans htx, hx1⟩, htx⟩
      simp only [k, Set.indicator_apply, hc]
    have hi : Icc (0 : ℝ) 1 ∩ Icc t 1 = Icc t 1 := by
      ext x
      constructor
      · intro hx
        exact hx.2
      · intro hx
        exact ⟨⟨ht.1.trans hx.1, hx.2⟩, hx⟩
    change (∫ x in Icc (0 : ℝ) 1, k x t) =
      (1 - t ^ 2) * f t / 2
    rw [hkt, setIntegral_indicator measurableSet_Icc]
    simp only [hi]
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.2]
    have hid : (∫ x : ℝ in t..1, x) = (1 - t ^ 2) / 2 := by
      convert (integral_id (a := t) (b := (1 : ℝ))) using 1
      ring
    rw [hid]
    ring
  have hki : Integrable (fun x => ∫ t, k x t ∂μ) μ := by
    exact hk.integral_prod_left
  constructor
  · change Integrable (fun x => x * ∫ t in Icc (0 : ℝ) x, f t) μ
    apply hki.congr
    filter_upwards [hae] with x hx
    exact hleft x hx
  · calc
      (∫ x in Icc (0 : ℝ) 1, x * ∫ t in Icc (0 : ℝ) x, f t) =
          ∫ x, ∫ t, k x t ∂μ ∂μ := by
        apply integral_congr_ae
        filter_upwards [hae] with x hx
        exact (hleft x hx).symm
      _ = ∫ t, ∫ x, k x t ∂μ ∂μ :=
        integral_integral_swap hk
      _ = ∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * f t / 2 := by
        apply integral_congr_ae
        filter_upwards [hae] with t ht
        exact hright t ht
      _ = (∫ t in Icc (0 : ℝ) 1, (1 - t ^ 2) * f t) / 2 := by
        rw [integral_div]

theorem odd_gap {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1) :
    (∫ x in Icc (0:ℝ) 1, (∫ t in Icc 0 x, d t)^2) ≤
      (∫ t in Icc (0:ℝ) 1, (1-t^2) * d t ^ 2) / 2 := by
  have hd2 : Measurable (fun t => d t ^ 2) := by
    fun_prop
  obtain ⟨hintegrable, hswap⟩ :=
    odd_gap_triangle_integral hd2
      (fun t => sq_nonneg (d t))
      (fun t => odd_gap_sq_le_one (hb t))
  by_cases hleft :
      IntegrableOn
        (fun x => (∫ t in Icc (0 : ℝ) x, d t) ^ 2)
        (Icc (0 : ℝ) 1)
  · calc
      (∫ x in Icc (0 : ℝ) 1, (∫ t in Icc 0 x, d t) ^ 2) ≤
          (∫ x in Icc (0 : ℝ) 1, x * ∫ t in Icc 0 x, d t ^ 2) := by
        apply integral_mono_ae hleft hintegrable
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact odd_gap_pointwise hd hb hx.1
      _ = _ := hswap
  · rw [integral_undef hleft, ← hswap]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg hx.1 (integral_nonneg (fun t => sq_nonneg (d t)))

end Midpoint
