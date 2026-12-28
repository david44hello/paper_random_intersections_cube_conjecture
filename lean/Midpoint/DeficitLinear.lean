-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerAsymptotic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem uniform_real (hk : Body K) {S : Set (Space n)} (hs : MeasurableSet S) :
    (uniform K).real S = vol (S ∩ K) / vol K := by
  rw [uniform_restrict hk, Measure.real,smul_apply,smul_eq_mul,Measure.restrict_apply hs,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem uniform_linear (hk : Body K) (A : Frame n) :
    MeasurePreserving A (uniform K) (uniform (A '' K)) := by
  have := uniform_prob hk
  have := uniform_prob (hk.frame A)
  have hm : Measurable A := A.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hm,?_⟩
  ext S hs
  rw [Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (uniform K).real (A ⁻¹' S) = (uniform (A '' K)).real S
  rw [uniform_real hk (hm hs),uniform_real (hk.frame A) hs,
    ← image_preimage_inter,RadialGap.vol_image,RadialGap.vol_image]
  exact (mul_div_mul_left _ _ (abs_ne_zero.mpr (by rw [← LinearEquiv.coe_det]; exact A.det.ne_zero))).symm

theorem midLaw_linear (hk : Body K) (A : Frame n) :
    MeasurePreserving A (midLaw K) (midLaw (A '' K)) := by
  have := uniform_prob hk
  have h := uniform_linear hk A
  have he : (A : Space n → Space n) ∘ mid = mid ∘ Prod.map A A := by
    ext p i; simp [mid,mul_add]
  refine ⟨h.measurable,?_⟩
  rw [midLaw,midLaw,Measure.map_map h.measurable mid_continuous.measurable,
    ← (h.prod h).map_eq,Measure.map_map mid_continuous.measurable
      (h.prod h).measurable,he]

theorem deficit_linear (hk : Body K) (A : Frame n) :
    deficit (A '' K) = deficit K := by
  have hm : MeasurableEmbedding A :=
    A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [deficit,deficit,G_linear hk,meanG,meanG,← (midLaw_linear hk A).integral_comp hm]
  congr 1
  apply integral_congr_ae
  filter_upwards [lens_full_ae hk] with s hs
  rw [lens_linear,G_linear hs.1]

end Midpoint
