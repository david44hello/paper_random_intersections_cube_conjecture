-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ConditionalLaw
public import Midpoint.External.TauCeti.MeasureTheory.Integral.ProductFormula

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {s : Space n}

def centerWeight (s : Space n) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (1-|s i|)

theorem centers_density (n : ℕ) : centers n = volume.withDensity centerWeight := by
  apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),volume_pi,
    Measure.restrict_pi_pi]
  unfold centerWeight triangular
  simp_rw [withDensity_apply _ (hA _)]
  exact TauCeti.lintegral_fin_nat_prod_eq_prod
    (f := fun _ t => ENNReal.ofReal (1-|t|)) (fun _ => by fun_prop)

theorem cube_measureReal {S : Set (Space n)} (hS : MeasurableSet S) :
    (Face.μ n).real S = vol (cube n ∩ S) / (2:ℝ)^n := by
  rw [← uniform_cube_eq,uniform_restrict (cube_body n),Measure.real,smul_apply,
    Measure.restrict_apply hS,inter_comm,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (vol (cube n))⁻¹ * _ = _
  rw [cube_vol, div_eq_inv_mul]
  rfl

theorem fiber_meas (hK : Body K) (s : Space n) : MeasurableSet (fiber K s) :=
  (hK.compact.measurableSet.prod hK.compact.measurableSet).preimage
    (show Measurable (fun z => cubePair (s,z)) by fun_prop)

theorem offset_cube (hs : ∀ i, |s i| < 1) :
    lens (cube n) s = offset s '' cube n := by
  rw [rescaled_lens (cube_body n) Subset.rfl s hs]
  have h : cube n ⊆ fiber (cube n) s := fun _ hz => cube_endpoints hs hz
  rw [inter_eq_left.mpr h]

theorem lens_ratio (hK : Body K) (hq : K ⊆ cube n) (hs : ∀ i, |s i| < 1) :
    vol (lens K s) / vol (lens (cube n) s) = R₂ K s := by
  let A := diagonal (fun i => 1 - |s i|) fun i => sub_pos.mpr (hs i)
  rw [rescaled_lens hK hq s hs,offset_cube hs,← fiber_mass,cube_measureReal (fiber_meas hK s)]
  change vol (A '' _) / vol (A '' _) = _
  rw [RadialGap.vol_image,RadialGap.vol_image, mul_div_mul_left _ _
    (abs_ne_zero.mpr (show LinearMap.det A.toLinearMap ≠ 0 from
      (by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det A).ne_zero))),cube_vol]

theorem fiber_rescale (hK : Body K) (hq : K ⊆ cube n) (hs : s ∈ interior K) :
    Body (cube n ∩ fiber K s) ∧ G (lens K s) = G (cube n ∩ fiber K s) := by
  have hm := interior_cube_strict (interior_mono hq hs)
  let A := diagonal (fun i => 1 - |s i|) fun i => sub_pos.mpr (hm i)
  have he : lens K s = A '' (cube n ∩ fiber K s) := rescaled_lens hK hq s hm
  have h := (body_lens hK hs).frame A.symm
  have h' : A.symm '' lens K s = cube n ∩ fiber K s := by
    rw [he, image_image]
    simp
  rw [h'] at h
  exact ⟨h,by rw [he,G_linear h]⟩

end Midpoint
