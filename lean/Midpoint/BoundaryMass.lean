-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FaceAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.RadialGap (theta profile rad)
open scoped Topology ENNReal
namespace Midpoint
variable {m : ℕ} {K : Set (Space (m+1))}

def layer (m : ℕ) (t : ℝ) := {z : Space m | faceDistance z < t}

theorem layer_meas (t : ℝ) : MeasurableSet (layer m t) :=
  measurableSet_lt faceDistance_cont.measurable measurable_const

theorem layer_mass {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (Face.μ m).real (layer m t) ≤ m*t := by
  have he : layer m t = (univ.pi (fun _ : Fin m => Icc (-(1-t)) (1-t)))ᶜ := by
    ext x
    rw [mem_compl_iff,mem_univ_pi]
    simp only [layer,mem_ofPred_eq,faceDistance,mem_Icc,← abs_le,← Real.norm_eq_abs,
      ← pi_norm_le_iff_of_nonneg (sub_nonneg.mpr ht'),not_le]
    constructor <;> intro h <;> linarith
  rw [he,measureReal_compl (MeasurableSet.univ_pi fun _ => measurableSet_Icc),probReal_univ,
    Face.μ,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have h : (Face.marginal (Icc (-(1-t)) (1-t))).toReal = 1-t :=
    mass_radius ⟨sub_nonneg.mpr ht',sub_le_self _ ht⟩
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simpa using pow_width (sub_nonneg.mpr ht') m

theorem layer_point {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {z : Space m} (hz : z ∈ cube m) {f : ℝ} (hf : 0 ≤ f) (hf' : f ≤ 1) :
    D t * f ≤ Q f + f * D (faceDistance z) + (layer m t).indicator (fun _ => D t * t) z := by
  have h₁ := D_nonneg ht ht'
  have h₂ := mul_nonneg hf (D_nonneg (face_nn hz) (face_one z))
  have h₃ := Q_nonneg hf hf'
  by_cases h : z ∈ layer m t
  · rw [indicator_of_mem h]
    rcases le_total f t with hf₀ | hf₀
    · linarith [mul_le_mul_of_nonneg_left hf₀ h₁]
    rw [Q]
    linarith [mul_le_mul_of_nonneg_left (D_mono ht hf₀ hf') hf,mul_nonneg h₁ ht]
  · rw [indicator_of_notMem h]
    have he : t ≤ faceDistance z := le_of_not_gt h
    linarith [mul_le_mul_of_nonneg_left (D_mono ht he (face_one z)) hf]

theorem layer_cutoff {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {f : Space m → ℝ}
    (hc : Continuous f) (hf : ∀ z ∈ cube m, f z ∈ Icc (0:ℝ) 1) :
    D t * (∫ z, f z ∂Face.μ m) ≤ (∫ z, Q (f z) ∂Face.μ m) +
      (∫ z, f z * D (faceDistance z) ∂Face.μ m) + D t * (m*t^2) := by
  have hq : Continuous (fun z => Q (f z)) := Q_cont.comp hc
  have hd : Continuous (fun z => f z * D (faceDistance z)) :=
    hc.mul (D_cont.comp faceDistance_cont)
  let A := layer m t
  have h : (∫ z, D t * f z ∂Face.μ m) ≤
      ∫ z, Q (f z) + f z * D (faceDistance z) + A.indicator (fun _ => D t * t) z ∂Face.μ m := by
    refine integral_mono_ae ((Face.int hc).const_mul _)
      (((Face.int hq).add (Face.int hd)).add ((integrable_const _).indicator (layer_meas t))) ?_
    filter_upwards [Face.ae_cube m] with z hz
    exact layer_point ht ht' hz (hf z hz).1 (hf z hz).2
  unfold A at h
  rw [integral_const_mul,integral_add (f := fun z => Q (f z) + f z * D (faceDistance z)) (Face.int (hq.add hd))
    ((integrable_const _).indicator (layer_meas t)), integral_add (Face.int hq) (Face.int hd),
    integral_indicator_const _ (layer_meas t),smul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_right (layer_mass (m := m) ht ht')
    (mul_nonneg (D_nonneg ht ht') ht)
  linarith

end Midpoint
