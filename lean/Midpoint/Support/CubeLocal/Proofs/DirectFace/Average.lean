-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Polar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

variable {H V : ℝ → Space n → ℝ}

theorem integrable_factor {w : ℝ → ℝ} (hw : Integrable w marginal) (hh : Continuous H.uncurry) :
    Integrable (Function.uncurry (fun t z => w t * H t z)) (marginal.prod (μ n)) := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (cube_body n).compact).bddAbove_image
    hh.norm.continuousOn
  apply (hw.comp_fst (μ n)).mul_bdd (c := B) hh.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae aeI,
    Measure.quasiMeasurePreserving_snd.ae (ae_cube n)] with p ht hz
  exact hB (mem_image_of_mem _ (mk_mem_prod ht hz))

theorem integrable_factor' {k : ℝ → ℝ} (hk : Continuous k)
    (hv : Integrable V.uncurry (marginal.prod (μ n))) :
    Integrable (Function.uncurry (fun t z => V t z * k t)) (marginal.prod (μ n)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hk.norm.continuousOn
  apply hv.mul_bdd (c := B) (hk.comp continuous_fst).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae aeI] with p ht
  exact hB (mem_image_of_mem _ ht)

theorem avg_polar (hh : Continuous H.uncurry)
    (hv : Integrable V.uncurry (marginal.prod (μ n))) {k w : ℝ → ℝ}
    (hk : Continuous k) (hw : Integrable w marginal)
    (h : ∀ᵐ z ∂μ n, Polar (fun t => H t z) (fun t => V t z) k w) :
    Polar (fun t => ∫ z, H t z ∂μ n) (fun t => ∫ z, V t z ∂μ n) k w := by
  have ha := integrable_factor (intM hk) hh
  have hb := integrable_factor' hk hv
  have hc := integrable_factor hw hh
  unfold Polar
  simp_rw [mul_comm (∫ z, H _ z ∂μ n) (k _), ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap ha, integral_integral_swap hb, integral_integral_swap hc,
    ← integral_add (f := fun z => ∫ t, V t z * k t ∂marginal)
      (g := fun z => ∫ t, w t * H t z ∂marginal) hb.integral_prod_right hc.integral_prod_right]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  unfold Polar at hz
  simpa only [mul_comm (k _) (H _ z)] using hz

theorem avg_diagonal {s : Finset ℝ} (hh : Continuous H.uncurry)
    (hv : Integrable V.uncurry (marginal.prod (μ n)))
    (hcont : Continuous fun t => ∫ z, H t z ∂μ n)
    (h : ∀ᵐ z ∂μ n, Fiber s (fun t => H t z) (fun t => V t z)) :
    Polar (fun t => ∫ z, H t z ∂μ n) (fun t => ∫ z, V t z ∂μ n)
      (fun t => ∫ z, H t z ∂μ n) (fun t => ∫ z, V t z ∂μ n) := by
  refine avg_polar hh hv hcont hv.integral_prod_left ?_
  filter_upwards [h] with z hz
  exact (avg_polar hh hv hz.cont hz.int (h.mono (fun _ hy => polar hy hz))).symm

theorem mean_sq_bound {u v : ℝ → ℝ} (hu : Continuous u) (hv : Integrable v marginal)
    (h : Polar u v u v) :
    (∫ t, u t^2 ∂marginal) ≤ ∫ t, 2 * |u t| * |v t| ∂marginal := by
  unfold Polar at h
  simp only [sq]
  rw [h,← two_mul, ← integral_const_mul]
  have hi := int_mul hu hv
  have hj : Integrable (fun t => 2 * |u t| * |v t|) marginal := by
    simp_rw [mul_assoc, mul_comm |u _|,← abs_mul]
    exact hi.abs.const_mul _
  apply integral_mono (hi.const_mul _) hj
  intro t
  simp only
  linarith [le_abs_self (v t*u t),abs_mul (v t) (u t)]

end Direct
end Face
end CubeLocal
