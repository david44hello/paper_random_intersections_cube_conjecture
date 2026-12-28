-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Branches

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {g : ℝ → ℝ}

theorem marginal_split (hg : UnitTest g) :
    (∫ x, g x ∂Face.marginal) = ∫ x, (g x + g (-x))/2 ∂seg := by
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    change Integrable g (volume.restrict (Ioc (min a b) (max a b)))
    let : IsFiniteMeasure (volume.restrict (Ioc (min a b) (max a b))) := ⟨by simp⟩
    exact bound_int hg.meas hg.abs
  rw [Face.marginal,integral_smul_measure, ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,
    integral_div,integral_add (g := fun x => g (-x)) (hg.int (μ := seg)) (flip_unit hg).int,seg, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_neg,
    neg_zero, ← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi 0 _)]
  ring

theorem avg_pairMass (hg : UnitTest g) :
    (∫ z, g (scalarMid z) ∂paired) = pairMass g := by
  have hp := hg.comp (show Measurable scalarMid by unfold scalarMid; fun_prop)
  rw [paired,integral_prod _ hp.int]
  exact marginal_split (adjoint_unit hg)

def localMean (g : ℝ → ℝ) (t : ℝ) :=
    (g ((1-t)/2) + g (-((1-t)/2))) / 2 + (1-t) * slopeEven g t

theorem localMean_int (hg : UnitTest g) :
    Integrable (localMean g) seg ∧ (∫ t, localMean g t ∂seg) = pairMass g := by
  have hm := hg.meas
  have h₁ : Integrable (fun t => (g ((1-t)/2) + g (-((1-t)/2)))/2) seg := by
    refine bound_int (by fun_prop) (C := 1) fun t => abs_le.mpr ?_
    constructor <;> linarith [hg.lo ((1-t)/2),hg.hi ((1-t)/2),hg.lo (-((1-t)/2)),hg.hi (-((1-t)/2))]
  have h₂ : Integrable (fun t => (1-t)*slopeEven g t) seg := by
    have hs := slope_even_bdd hg
    refine Integrable.of_bound (((measurable_const.sub measurable_id).mul hs.meas).aestronglyMeasurable)
      1 ?_
    filter_upwards [seg_ae] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans (hs.bound _)
  refine ⟨h₁.add h₂,?_⟩
  unfold localMean
  rw [integral_add h₁ h₂,pairMass_formula hg,adjoint_window,
    window_origin hm hg.abs]
  rfl

theorem energySeg_int {d : ℝ → ℝ} (hd : BddOne d) :
    Integrable (fun t => (1-t^2)*d t^2) seg := by
  have he := hd.pow 2
  refine Integrable.of_bound
    (((measurable_const.sub (measurable_id.pow_const 2)).mul he.meas).aestronglyMeasurable) 1 ?_
  filter_upwards [seg_ae] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (sq_nonneg _))).trans (he.bound _)

theorem local_energy (g : ℝ → ℝ) (m t : ℝ) :
    2*m * localMean g t - m^2 + (1-t^2)*slopeEven g t^2 + (1-t^2)*slopeOdd g t^2 ≤
    localMean (fun x => g x^2) t := by
  let z := ((1-t)*(g ((1+t)/2) - g (-((1+t)/2))) +
      (1+t)*(g (-((1-t)/2)) - g ((1-t)/2)))/4
  have ha := sq_nonneg z
  have hb := sq_nonneg (localMean g t - m)
  unfold z at ha
  unfold localMean slopeEven slopePlus reflected at hb
  unfold localMean slopeEven slopeOdd slopePlus reflected
  simp only [neg_neg] at hb ⊢
  linear_combination ha + hb

theorem pair_energy (hg : UnitTest g) :
    pairMass g ^ 2 + energySeg (slopeEven g) + energySeg (slopeOdd g) ≤
      ∫ z, g (scalarMid z) ^ 2 ∂paired := by
  have hg₂ : UnitTest (fun x => g x ^ 2) := by simpa only [sq] using hg.mul hg
  have he := energySeg_int (slope_even_bdd hg)
  have ho := energySeg_int (slope_odd_bdd hg)
  obtain ⟨hi,hm⟩ := localMean_int hg
  obtain ⟨hi',hm'⟩ := localMean_int hg₂
  let m := pairMass g
  let a := fun t => 2*m * localMean g t - m^2
  let b := fun t => (1-t^2)*slopeEven g t^2
  let c := fun t => (1-t^2)*slopeOdd g t^2
  have ha : Integrable a seg := (hi.const_mul _).sub (integrable_const _)
  have hab : Integrable (fun x => a x + b x) seg := ha.add he
  have ht : (∫ t, a t + b t + c t ∂seg) ≤ ∫ t, localMean (fun x => g x ^ 2) t ∂seg :=
    integral_mono (hab.add ho) hi' (local_energy g m)
  rw [integral_add hab ho, integral_add ha he,hm',← avg_pairMass hg₂] at ht
  unfold a at ht
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,hm, integral_const,
    probReal_univ,one_smul] at ht
  unfold energySeg
  unfold m at ht
  linarith only [ht]

end Midpoint
