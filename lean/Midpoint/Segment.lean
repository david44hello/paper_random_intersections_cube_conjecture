-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DualNorm
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def seg : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
instance : IsProbabilityMeasure seg := ⟨by simp [seg]⟩

theorem seg_ae : ∀ᵐ x ∂seg, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem seg_ae_open : ∀ᵐ x ∂seg, x ∈ Ioo (0:ℝ) 1 := by
  rw [seg, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem seg_measure {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    seg.real (Ici t) = 1-t := by
  rw [seg, Measure.real, Measure.restrict_apply measurableSet_Ici,
    show Ici t ∩ Icc (0:ℝ) 1 = Icc t 1 from by
      ext x; simp only [mem_inter_iff,mem_Ici,mem_Icc]; exact
        ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

def primSeg (d : ℝ → ℝ) (x : ℝ) := ∫ t in Icc 0 x, d t

theorem primSeg_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (d : ℝ → ℝ) :
    primSeg d x = ∫ t, (Iic x).indicator d t ∂seg := by
  rw [integral_indicator measurableSet_Iic, seg, Measure.restrict_restrict measurableSet_Iic,
    show Iic x ∩ Icc (0:ℝ) 1 = Icc 0 x from by
      ext t; simp only [mem_inter_iff,mem_Iic,mem_Icc]; exact
        ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hx.2⟩⟩]
  rfl

theorem primSeg_mean {d : ℝ → ℝ} (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1) :
    (∫ x, primSeg d x ∂seg) = ∫ t, (1-t)*d t ∂seg := by
  let F := fun x t : ℝ => (Iic x).indicator d t
  have hi : Integrable (Function.uncurry F) (seg.prod seg) := by
    have hm : Measurable (Function.uncurry F) :=
      (hd.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
    refine bound_int hm (C := 1) fun p => ?_
    by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry,F,h,hb]
  calc
    _ = ∫ x, ∫ t, F x t ∂seg ∂seg :=
      integral_congr_ae (seg_ae.mono fun _ hx => primSeg_eq hx d)
    _ = ∫ t, ∫ x, F x t ∂seg ∂seg := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (seg_ae.mono fun t ht => ?_)
      have he : (fun x => F x t) = (Ici t).indicator (fun _ => d t) := by
        funext x
        simp [F, indicator]
      change (∫ x, F x t ∂seg) = _
      rw [he, integral_indicator measurableSet_Ici,setIntegral_const,seg_measure ht,smul_eq_mul]

theorem seg_cs {f g : ℝ → ℝ}
    (hf : Integrable (fun x => f x ^ 2) seg) (hg : Integrable (fun x => g x ^ 2) seg)
    (hfg : Integrable (fun x => f x * g x) seg) :
    (∫ x, f x*g x ∂seg)^2 ≤ (∫ x, f x^2 ∂seg) * (∫ x, g x^2 ∂seg) := by
  have h (t : ℝ) : 0 ≤ (∫ x, f x^2 ∂seg) * (t*t) +
      (2 * ∫ x, f x*g x ∂seg) * t + ∫ x, g x^2 ∂seg := by
    rw [← integral_mul_const,← integral_const_mul,← integral_mul_const,
      ← integral_add (hf.mul_const _) ((hfg.const_mul _).mul_const _),
      ← integral_add (f := fun x => f x ^ 2 * (t*t) + 2 * (f x * g x) * t)
        ((hf.mul_const _).add ((hfg.const_mul _).mul_const _)) hg]
    apply integral_nonneg
    intro x
    change 0 ≤ f x^2*(t*t) + 2*(f x*g x)*t + g x^2
    nlinarith only [sq_nonneg (t*f x+g x)]
  have hh := discrim_le_zero h
  unfold discrim at hh
  nlinarith only [hh]

theorem seg_reflect (f : ℝ → ℝ) : (∫ x, f (1-x) ∂seg) = ∫ x, f x ∂seg := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) f 1
  rw [sub_self, sub_zero] at h
  simpa [seg, integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one] using h

theorem seg_integrable_reflect (f : ℝ → ℝ) (hf : Integrable f seg) :
    Integrable (fun x => f (1-x)) seg := by
  have h : IntervalIntegrable f volume (0:ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf
  have h' := h.comp_sub_left 1
  rw [sub_self,sub_zero] at h'
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp h'.symm

end Midpoint
