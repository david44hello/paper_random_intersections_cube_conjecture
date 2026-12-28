-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Conditionals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ} (R : Rect n) {q : Density n}

theorem Rect.cond_cont (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    Continuous (fun u => R.cond q i (Function.update x i u)) :=
  (R.cond_smooth hq i).continuous.comp (by fun_prop)

theorem Rect.cdf_range (hq : SmoothPositive q) (i : Fin n) {x : Space n}
    (hx : x ∈ R.region) : R.cdf q i x ∈ Icc (0:ℝ) 1 := by
  have hc := R.cond_cont hq i x
  have hm := R.cond_avg hq i x
  have hp : ∀ t, 0 ≤ R.cond q i (Function.update x i t) := fun t => (R.cond_pos hq _ _).le
  unfold Rect.cdf primitive
  refine ⟨intervalIntegral.integral_nonneg (hx.1 i) (fun t _ => hp t),?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ (x i)) (hc.intervalIntegrable _ _)] at hm
  exact le_trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg (hx.2 i) (fun t _ => hp t))) hm.le

theorem Rect.coord_bound (hq : SmoothPositive q) (i : Fin n) {x : Space n}
    (hx : x ∈ R.region) : |R.coord q i x| ≤ 1 := by
  obtain ⟨h,h'⟩ := R.cdf_range hq i hx
  rw [Rect.coord,abs_le]
  constructor <;> linarith

theorem Rect.cond_factor (hq : SmoothPositive q) (i : Fin n) (x : Space n) (t : ℝ) :
    R.marginal q (i.val+1) (Function.update x i t) =
      (R.side i * R.marginal q i.val x) * R.cond q i (Function.update x i t) := by
  rw [Rect.cond,R.marginal_update q _ i le_rfl,mul_div_cancel₀ _
    (mul_pos (R.side_pos i) (R.mpos hq _ _)).ne']

theorem Rect.cdf_transport (hq : SmoothPositive q) (i : Fin n) {c : ℝ}
    {A : Set ℝ} (hm : MeasurableSet A)
    (hA : ∀ x : Space n, (∫ t in R.lo i..R.hi i,
      ((R.cdf q i ∘ Function.update x i) ⁻¹' A).indicator
        (fun u => R.cond q i (Function.update x i u)) t) = c) :
    (∫ x in R.region, (R.cdf q i ⁻¹' A).indicator q x) = c * R.mass q := by
  let S := R.cdf q i ⁻¹' A
  have hS : MeasurableSet S := hm.preimage (R.cdf_smooth hq i).continuous.measurable
  have he : ∀ j : Fin n, i.val+1 ≤ j.val → ∀ x t, Function.update x j t ∈ S ↔ x ∈ S := by
    intro j hj x t
    simp [S,R.cdf_later q (show i < j from hj)]
  have hi := (R.marginal_smooth hq.smooth (i.val+1)).continuous
  rw [R.integral,
    integral_indicator hS,R.marginal_integral hq.smooth (i.val+1) i.isLt hS he,
    ← integral_indicator hS,← R.average i (hi.measurable.indicator hS) ((R.integrable hi).indicator hS),
    Rect.mass,R.integral,← R.marginal_mass hq.smooth i.val i.isLt.le,mul_left_comm c]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [R.int_ν]
  have h : (fun t => S.indicator (R.marginal q (i.val+1)) (Function.update x i t)) =
      (fun t => (R.side i * R.marginal q i.val x) *
        ((R.cdf q i ∘ Function.update x i) ⁻¹' A).indicator
          (fun u => R.cond q i (Function.update x i u)) t) := by
    ext t
    by_cases h : R.cdf q i (Function.update x i t) ∈ A <;>
      simp [S,indicator,h,R.cond_factor hq]
  rw [h,intervalIntegral.integral_const_mul,hA]
  have hs := R.side_pos i
  field_simp

theorem Rect.cdf_le (hq : SmoothPositive q) (i : Fin n) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ x in R.region, (R.cdf q i ⁻¹' Iic c).indicator q x) = c * R.mass q := by
  apply R.cdf_transport hq i measurableSet_Iic
  intro x
  have h := Midpoint.cdf_transport (R.lt i) _ (R.cond_cont hq i x)
    (fun t => R.cond_pos hq i _) (R.cond_avg hq i x) c hc
  simpa only [indicator,mem_preimage,Function.comp_apply,Rect.cdf_update,mem_Iic] using h

theorem Rect.cdf_lt (hq : SmoothPositive q) (i : Fin n) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ x in R.region, (R.cdf q i ⁻¹' Iio c).indicator q x) = c * R.mass q := by
  apply R.cdf_transport hq i measurableSet_Iio
  intro x
  have h := Midpoint.cdf_transport_lt (R.lt i) _ (R.cond_cont hq i x)
    (fun t => R.cond_pos hq i _) (R.cond_avg hq i x) c hc
  simpa only [indicator,mem_preimage,Function.comp_apply,Rect.cdf_update,mem_Iio] using h

def orderSign (x y : ℝ) : ℝ :=
  (if y ≤ x then 1 else 0) + (if y < x then 1 else 0) - 1

theorem orderSign_skew (x y : ℝ) : orderSign x y = -orderSign y x := by
  unfold orderSign
  split_ifs <;> linarith

theorem orderSign_abs (x y : ℝ) : |orderSign x y| ≤ 1 := by
  unfold orderSign
  split_ifs <;> norm_num

theorem orderSign_meas {α : Type} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => orderSign (f x) (g x) :=
  ((Measurable.ite (measurableSet_le hg hf) measurable_const measurable_const).add
    (Measurable.ite (measurableSet_lt hg hf) measurable_const measurable_const)).sub measurable_const

theorem Rect.orderSign_avg (hq : SmoothPositive q) (i : Fin n) {x : Space n} (hx : x ∈ R.region) :
    (∫ y in R.region, orderSign (R.cdf q i x) (R.cdf q i y)*q y) =
      R.coord q i x * R.mass q := by
  let c := R.cdf q i x
  have hc := R.cdf_range hq i hx
  let A := R.cdf q i ⁻¹' Iic c
  let B := R.cdf q i ⁻¹' Iio c
  have hm := (R.cdf_smooth hq i).continuous.measurable
  have hi : IntegrableOn q R.region := hq.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have ha : Integrable (A.indicator q) (volume.restrict R.region) :=
    hi.indicator (hm measurableSet_Iic)
  have hb : Integrable (B.indicator q) (volume.restrict R.region) :=
    hi.indicator (hm measurableSet_Iio)
  have he : (fun y => orderSign (R.cdf q i x) (R.cdf q i y)*q y) =
      fun y => A.indicator q y + B.indicator q y - q y := by
    ext y
    simp only [A,B,c,indicator,mem_preimage,mem_Iic,mem_Iio,orderSign]
    split_ifs <;> ring
  rw [he,integral_sub (f := fun y => A.indicator q y + B.indicator q y) (ha.add hb) hi,
    integral_add ha hb]
  unfold A B c
  rw [R.cdf_le hq i hc,R.cdf_lt hq i hc,Rect.mass,Rect.coord]
  ring

end Midpoint
