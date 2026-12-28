-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.KernelAverage
public import Midpoint.KernelBounds
public import Midpoint.Exceptional

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def frontAvg (f : ℝ → ℝ) (s : ℝ) := ∫ z, f (s+(1-|s|)*z) ∂Face.marginal
def twoStep (f : ℝ → ℝ) := adjointAvg (frontAvg f)

variable {f g : ℝ → ℝ}

theorem front_unit (hf : UnitTest f) : UnitTest (frontAvg f) :=
  (hf.comp (show Measurable (fun p : ℝ × ℝ => p.1 + (1-|p.1|)*p.2) by fun_prop)).avg

theorem front_even (hf : UnitTest f) (hs : ∀ x, f (-x) = f x) (s : ℝ) :
    frontAvg f (-s) = frontAvg f s := by
  have hm : Measurable (fun z => f (-s+(1-|-s|)*z)) := hf.meas.comp (by fun_prop)
  rw [frontAvg,frontAvg,← transfer reflect_marginal hm]
  simp_rw [abs_neg,mul_neg,← neg_add,hs]

theorem twoStep_even (hf : UnitTest f) (hs : ∀ x, f (-x) = f x) (s : ℝ) :
    twoStep f (-s) = twoStep f s := by
  have he : reflected (frontAvg f) = frontAvg f := funext (front_even hf hs)
  rw [twoStep,adjoint_flip (front_unit hf),he]

theorem scalar_pairing (hf : UnitTest f) (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    (∫ x, f x * adjointAvg g x ∂Face.marginal) = ∫ s, frontAvg f s * g s ∂triangular := by
  let G := fun z : ℝ × ℝ => f z.1 * g (scalarMid z)
  have hm : Measurable G :=
    (hf.meas.comp measurable_fst).mul (hg.comp (by unfold scalarMid; fun_prop))
  have hi : Integrable G (Face.marginal.prod Face.marginal) := by
    refine bound_int hm (C := C) fun z => ?_
    unfold G
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs z.1)).trans (hb _)
  have he (z : ℝ × ℝ) : scalarMid (endpointPair z) = z.1 := by
    simp [scalarMid,endpointPair]
  have hj := (endpointPair_preserving.integrable_comp hm.aestronglyMeasurable).mpr hi
  have ht := transfer endpointPair_preserving hm
  rw [integral_prod _ hi,integral_prod (fun z => G (endpointPair z)) hj] at ht
  simp only [G,he,integral_const_mul,integral_mul_const] at ht
  exact ht.symm

theorem adjoint_bdd {C : ℝ} (hb : ∀ x, |g x| ≤ C) (x) : |adjointAvg g x| ≤ C := by
  simpa [adjointAvg] using norm_integral_le_of_norm_le_const (μ := Face.marginal)
    (f := fun y => g ((x+y)/2)) (C := C) (ae_of_all _ fun t => by simpa using hb ((x+t)/2))

theorem even_integrate (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    (∫ t, f t ∂Face.marginal) = ∫ t, f t ∂seg := by
  rw [marginal_split hf]
  simp_rw [hs,add_self_div_two]

theorem scalar_split_bounded (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂Face.marginal) = ∫ x, (g x + g (-x))/2 ∂seg := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    change Integrable g (volume.restrict (Ioc (min a b) (max a b)))
    let : IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b))) := ⟨by simp⟩
    exact bound_int hg hb
  have hn : Integrable (fun x => g (-x)) seg :=
    bound_int (hg.comp measurable_neg) (C := C) fun _ => hb _
  rw [Face.marginal,integral_smul_measure, ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,
    integral_div,integral_add (bound_int hg hb) hn,seg, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_neg,
    neg_zero, ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
  ring

theorem symm_row {x t : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    (adjointAvg (rowTest x) t + adjointAvg (rowTest x) (-t))/2 = rowKernel x t := by
  have ha : |t| < 1 := (abs_of_nonneg ht.1).trans_lt ht.2
  have hh : -t ≤ x := by linarith [hx.1,ht.1]
  rw [row_test_avg hx ha,row_test_avg hx ((abs_neg _).trans_lt ha),
    max_eq_left hh,min_eq_right hh,sub_neg_eq_add,rowKernel]
  rcases le_total t x with h|h
  · rw [max_eq_left h,min_eq_right h]; ring
  rw [max_eq_right h,min_eq_left h]
  ring

theorem twoStep_kernel (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) :
    twoStep f x = ∫ t, f t * rowKernel x t ∂seg := by
  have hm := rowTest_meas x
  have hi : Measurable (adjointAvg (rowTest x)) :=
    (hm.comp (show Measurable scalarMid by unfold scalarMid; fun_prop)).stronglyMeasurable.integral_prod_right'.measurable
  have hb (t) : |f t * adjointAvg (rowTest x) t| ≤ ((1-x)/2)⁻¹ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.abs _)).trans
      (adjoint_bdd (rowTest_bound hx) _)
  rw [twoStep,← rowTest_integral hx (front_unit hf).meas,
    ← scalar_pairing hf hm (rowTest_bound hx),scalar_split_bounded (g := fun t => f t * adjointAvg (rowTest x) t) (hf.meas.mul hi) hb]
  apply integral_congr_ae
  filter_upwards [seg_ae_open] with t ht
  rw [hs,← mul_add,mul_div_assoc, symm_row hx ⟨ht.1.le,ht.2⟩]

end Midpoint
