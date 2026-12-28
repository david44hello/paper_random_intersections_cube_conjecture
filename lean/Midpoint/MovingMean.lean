-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

def windowAvg (g : ℝ → ℝ) (x : ℝ) :=
  (2:ℝ)⁻¹ * ∫ y in Icc (-1:ℝ) 1, g ((x+y)/2)

private lemma window_integral_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc a b, f t) = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

private lemma window_bounded_intervalIntegrable {f : ℝ → ℝ}
    (hf : Measurable f) (hb : ∀ t, |f t| ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  change Integrable f (volume.restrict (Ioc (min a b) (max a b)))
  let : IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b))) :=
    ⟨by simp⟩
  refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using hb t

private lemma windowAvg_eq_interval (g : ℝ → ℝ) (x : ℝ) :
    windowAvg g x =
      (2 : ℝ)⁻¹ * ∫ t in (-1 + x)..(1 + x), g (t / 2) := by
  let f : ℝ → ℝ := fun t => g (t / 2)
  unfold windowAvg
  rw [window_integral_Icc _ (by norm_num : (-1 : ℝ) ≤ 1)]
  have hfun :
      (fun y : ℝ => g ((x + y) / 2)) =
        (fun y : ℝ => f (y + x)) := by
    funext y
    dsimp [f]
    rw [add_comm x y]
  rw [hfun, intervalIntegral.integral_comp_add_right (f := f)]

theorem window_origin {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ t, |g t| ≤ 1) :
    windowAvg g 0 = ∫ t in Icc (0:ℝ) 1, (g ((1-t)/2) + g (-((1-t)/2))) / 2 := by
  let f : ℝ → ℝ := fun t => g (t / 2)
  have hf : Measurable f := by
    dsimp [f]
    exact hg.comp (measurable_id.div_const (2 : ℝ))
  have hfb : ∀ t, |f t| ≤ 1 := fun t => hb (t / 2)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    window_bounded_intervalIntegrable hf hfb a b
  have hip : IntervalIntegrable (fun t : ℝ => f (1 - t)) volume 0 1 :=
    window_bounded_intervalIntegrable
      (hf.comp (measurable_const.sub measurable_id))
      (fun t => hfb (1 - t)) 0 1
  have him : IntervalIntegrable (fun t : ℝ => f (t - 1)) volume 0 1 :=
    window_bounded_intervalIntegrable
      (hf.comp (measurable_id.sub_const (1 : ℝ)))
      (fun t => hfb (t - 1)) 0 1
  have hreflect :
      (∫ t in (0 : ℝ)..1, f (1 - t)) =
        ∫ t in (0 : ℝ)..1, f t := by
    rw [intervalIntegral.integral_comp_sub_left (f := f)]
    norm_num
  have htranslate :
      (∫ t in (0 : ℝ)..1, f (t - 1)) =
        ∫ t in (-1 : ℝ)..0, f t := by
    rw [intervalIntegral.integral_comp_sub_right (f := f)]
    norm_num
  have hfun :
      (fun t : ℝ => (g ((1 - t) / 2) + g (-((1 - t) / 2))) / 2) =
        (fun t : ℝ => (f (1 - t) + f (t - 1)) / 2) := by
    funext t
    dsimp [f]
    rw [show -((1 - t) / 2) = (t - 1) / 2 by ring]
  have htarget :
      (∫ t in Icc (0 : ℝ) 1,
        (g ((1 - t) / 2) + g (-((1 - t) / 2))) / 2) =
      ((∫ t in (0 : ℝ)..1, f t) +
        (∫ t in (-1 : ℝ)..0, f t)) / 2 := by
    rw [hfun, window_integral_Icc _ (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_div,
      intervalIntegral.integral_add hip him, hreflect, htranslate]
  have hbase :
      windowAvg g 0 = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
    simpa only [add_zero] using windowAvg_eq_interval g 0
  have hsplit :
      (∫ t in (-1 : ℝ)..0, f t) + (∫ t in (0 : ℝ)..1, f t) =
        ∫ t in (-1 : ℝ)..1, f t :=
    intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)
  rw [hbase, htarget, ← hsplit]
  ring

theorem window_shift {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ t, |g t| ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) (_hx' : x ≤ 1) :
    windowAvg g x = windowAvg g 0 +
      ∫ t in Icc 0 x, (g ((1+t)/2) - g (-((1-t)/2))) / 2 := by
  let f : ℝ → ℝ := fun t => g (t / 2)
  have hf : Measurable f := by
    dsimp [f]
    exact hg.comp (measurable_id.div_const (2 : ℝ))
  have hfb : ∀ t, |f t| ≤ 1 := fun t => hb (t / 2)
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    window_bounded_intervalIntegrable hf hfb a b
  have hip : IntervalIntegrable (fun t : ℝ => f (t + 1)) volume 0 x :=
    window_bounded_intervalIntegrable
      (hf.comp (measurable_id.add_const (1 : ℝ)))
      (fun t => hfb (t + 1)) 0 x
  have him : IntervalIntegrable (fun t : ℝ => f (t - 1)) volume 0 x :=
    window_bounded_intervalIntegrable
      (hf.comp (measurable_id.sub_const (1 : ℝ)))
      (fun t => hfb (t - 1)) 0 x
  have hplus :
      (∫ t in (0 : ℝ)..x, f (t + 1)) =
        ∫ t in (1 : ℝ)..(1 + x), f t := by
    rw [intervalIntegral.integral_comp_add_right (f := f)]
    congr 1 <;> ring
  have hminus :
      (∫ t in (0 : ℝ)..x, f (t - 1)) =
        ∫ t in (-1 : ℝ)..(-1 + x), f t := by
    rw [intervalIntegral.integral_comp_sub_right (f := f)]
    congr 1 <;> ring
  have hfun :
      (fun t : ℝ => (g ((1 + t) / 2) - g (-((1 - t) / 2))) / 2) =
        (fun t : ℝ => (f (t + 1) - f (t - 1)) / 2) := by
    funext t
    dsimp [f]
    rw [show (1 + t) / 2 = (t + 1) / 2 by ring,
      show -((1 - t) / 2) = (t - 1) / 2 by ring]
  have htarget :
      (∫ t in Icc (0 : ℝ) x,
        (g ((1 + t) / 2) - g (-((1 - t) / 2))) / 2) =
      ((∫ t in (1 : ℝ)..(1 + x), f t) -
        (∫ t in (-1 : ℝ)..(-1 + x), f t)) / 2 := by
    rw [hfun, window_integral_Icc _ hx, intervalIntegral.integral_div,
      intervalIntegral.integral_sub hip him, hplus, hminus]
  have hcurrent :
      windowAvg g x =
        (2 : ℝ)⁻¹ * ∫ t in (-1 + x)..(1 + x), f t :=
    windowAvg_eq_interval g x
  have hbase :
      windowAvg g 0 = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
    simpa only [add_zero] using windowAvg_eq_interval g 0
  have hsplit₁ :
      (∫ t in (-1 : ℝ)..(-1 + x), f t) +
          (∫ t in (-1 + x)..(1 + x), f t) =
        ∫ t in (-1 : ℝ)..(1 + x), f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi (-1) (-1 + x)) (hi (-1 + x) (1 + x))
  have hsplit₂ :
      (∫ t in (-1 : ℝ)..1, f t) +
          (∫ t in (1 : ℝ)..(1 + x), f t) =
        ∫ t in (-1 : ℝ)..(1 + x), f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi (-1) 1) (hi 1 (1 + x))
  rw [hcurrent, hbase, htarget]
  linarith only [hsplit₁, hsplit₂]

end Midpoint
