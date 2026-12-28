-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Defs
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Face

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open scoped NNReal
variable {g : Density m} {k : ℝ≥0}

theorem weighted_int (hg : LipschitzWith k g) (i : Fin m) :
    IntegrableOn (fun z => Face.W z i ^ 2 * lineDeriv ℝ g z (Face.e i)) (cube m) := by
  have hi : IntegrableOn (fun z => lineDeriv ℝ g z (Face.e i)) (cube m) := by
    refine (integrableOn_const (C := (k:ℝ) * ‖Face.e i‖)
      (cube_body m).compact.measure_lt_top.ne).mono'
      (measurable_lineDeriv hg.continuous).aestronglyMeasurable ?_
    filter_upwards with z
    exact norm_lineDeriv_le_of_lipschitz ℝ hg
  exact hi.continuousOn_mul (by fun_prop) (cube_body m).compact

private theorem iparts {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f (-1) 1) :
    (∫ x in (-1:ℝ)..1, (1 - x ^ 2)^2 * deriv f x) =
      ∫ x in (-1:ℝ)..1, 4 * (x * (1 - x ^ 2) * f x) := by
  let p := fun x : ℝ => (1 - x ^ 2)^2
  have hp : ContDiff ℝ 1 p := by unfold p; fun_prop
  have hd (x : ℝ) : deriv p x = -(4 * (x * (1 - x ^ 2))) := by
    have h := (((hasDerivAt_id' x).pow 2).const_sub 1).pow 2
    have h' : HasDerivAt p (-(4 * (x * (1 - x ^ 2)))) x := by
      convert h using 1
      simp only [Pi.pow_apply]
      ring
    exact h'.deriv
  rw [hp.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hf]
  simp only [hd, neg_mul, intervalIntegral.integral_neg]
  norm_num [p, mul_assoc]

theorem integral_parts (hg : LipschitzWith k g) (i : Fin m) :
    (∫ z in cube m, Face.W z i ^ 2 * lineDeriv ℝ g z (Face.e i)) =
      ∫ z in cube m, 4 * (z i * Face.W z i * g z) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ l =>
    have hc : Continuous fun z : Space (l+1) => 4 * (z i * Face.W z i * g z) := by
      exact continuous_const.mul (((continuous_apply i).mul (Face.cont_W i)).mul hg.continuous)
    rw [RadialGap.integrate_coordinate i (weighted_int hg i),
      RadialGap.integrate_coordinate i (hc.continuousOn.integrableOn_compact (cube_body _).compact)]
    apply setIntegral_congr_fun (cube_body _).compact.measurableSet
    intro z _
    let r : ℝ → Space (l+1) := fun t => i.insertNth t z
    have hr : ContDiff ℝ 1 r := by
      have he : r = fun t => (i.insertNth 0 z : Space (l+1)) + t • Pi.single i 1 :=
        funext fun t => by rw [RadialGap.insert_shift, zero_add]
      rw [he]
      fun_prop
    have hac := hg.comp_absolutelyContinuousOnInterval
      (hr.contDiffOn.absolutelyContinuousOnInterval (a := -1) (b := 1))
    simp only [Face.W, Face.e, Fin.insertNth_apply_same, RadialGap.lineDeriv_insert]
    exact iparts hac

theorem slope_eq_beta (hg : LipschitzWith k g) (i : Fin m) : slope g i = Face.β g i := by
  have he : (∫ z in cube m, Face.W z i ^ 2 * Face.grad g z i) =
      ∫ z in cube m, Face.W z i ^ 2 * lineDeriv ℝ g z (Face.e i) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))] with z hz
    rw [hz.lineDeriv_eq_fderiv]
    rfl
  unfold slope mean Face.β
  rw [Face.μ_eq, integral_smul_measure, integral_smul_measure, he, integral_parts hg,
    integral_const_mul]
  simp only [smul_eq_mul]
  ring

end Fit
end CubeLocal
