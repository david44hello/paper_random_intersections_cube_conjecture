-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Midpoint.ProductLaw
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ}

structure Rect (n : ℕ) where
  lo : Space n
  hi : Space n
  lt : ∀ i, lo i < hi i

def Rect.region (R : Rect n) := Icc R.lo R.hi
def Rect.side (R : Rect n) (i : Fin n) := R.hi i - R.lo i
def Rect.size (R : Rect n) := ∏ i, R.side i

theorem Rect.side_pos (R : Rect n) (i : Fin n) : 0 < R.side i := sub_pos.mpr (R.lt i)
theorem Rect.size_pos (R : Rect n) : 0 < R.size :=
  Finset.prod_pos fun i _ => R.side_pos i

theorem Rect.interior_coord {a b x : Space n} (hx : x ∈ interior (Icc a b)) (i : Fin n) :
    x i ∈ Ioo (a i) (b i) := by
  rw [← interior_Icc,mem_interior_iff_mem_nhds]
  have h : Continuous (fun t => Function.update x i t) := by fun_prop
  have hm : Icc a b ∈ 𝓝 (Function.update x i (x i)) := by
    simpa using mem_interior_iff_mem_nhds.mp hx
  filter_upwards [h.continuousAt hm] with t ht
  have he : Function.update x i t ∈ Icc a b := ht
  simpa using (show Function.update x i t i ∈ Icc (a i) (b i) from ⟨he.1 i,he.2 i⟩)

theorem Rect.nondegenerate {a b : Space n} {p : Density n}
    (hm : (∫ x, p x) = 1) (hs : tsupport p ⊆ interior (Icc a b)) :
    ∀ i, a i < b i := by
  have h : ∃ x, p x ≠ 0 := by
    by_contra! h
    simp [h] at hm
  obtain ⟨x,hx⟩ := h
  exact fun i => ((Rect.interior_coord (hs (subset_tsupport p hx)) i).1).trans
    (Rect.interior_coord (hs (subset_tsupport p hx)) i).2

def Rect.ν (R : Rect n) (i : Fin n) : Measure ℝ :=
  (ENNReal.ofReal (R.side i))⁻¹ • volume.restrict (Icc (R.lo i) (R.hi i))

def Rect.μ (R : Rect n) : Measure (Space n) := Measure.pi R.ν

instance (R : Rect n) (i : Fin n) : IsProbabilityMeasure (R.ν i) where
  measure_univ := by
    rw [Rect.ν,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (R.side_pos i)).ne' ENNReal.ofReal_ne_top

instance (R : Rect n) : IsProbabilityMeasure R.μ := by unfold Rect.μ; infer_instance

theorem Rect.μ_eq (R : Rect n) :
    R.μ = (ENNReal.ofReal R.size)⁻¹ • volume.restrict R.region := by
  rw [Rect.region,← pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro S _
  simp only [smul_apply,smul_eq_mul,Measure.pi_pi,Rect.ν,Finset.prod_mul_distrib,
    Rect.size, ENNReal.ofReal_prod_of_nonneg (fun i _ => (R.side_pos i).le)]
  rw [ENNReal.prod_inv_distrib]
  exact fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top

theorem Rect.ae (R : Rect n) : ∀ᵐ x ∂R.μ, x ∈ R.region := by
  rw [R.μ_eq]
  exact (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _)

theorem Rect.integrable (R : Rect n) {f : Space n → ℝ} (hf : Continuous f) :
    Integrable f R.μ := by
  rw [R.μ_eq]
  exact (hf.continuousOn.integrableOn_compact isCompact_Icc).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr R.size_pos).ne')

theorem Rect.integral (R : Rect n) (f : Space n → ℝ) :
    (∫ x in R.region, f x) = R.size * ∫ x, f x ∂R.μ := by
  rw [R.μ_eq,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal R.size_pos.le,
    smul_eq_mul,mul_inv_cancel_left₀ R.size_pos.ne']

theorem Rect.int_ν (R : Rect n) (i : Fin n) (f : ℝ → ℝ) :
    (∫ t, f t ∂R.ν i) = (∫ t in R.lo i..R.hi i, f t)/R.side i := by
  rw [Rect.ν,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (R.side_pos i).le,
    smul_eq_mul,div_eq_inv_mul,intervalIntegral.integral_of_le (R.lt i).le,integral_Icc_eq_integral_Ioc]

theorem Rect.resample (R : Rect n) (i : Fin n) :
    MeasurePreserving (fun p : Space n × ℝ => Function.update p.1 i p.2)
      (R.μ.prod (R.ν i)) R.μ := by
  refine ⟨measurable_update',Measure.ext_of_lintegral _ ?_⟩
  intro f hf
  rw [lintegral_map hf measurable_update',lintegral_prod _ (by exact (hf.comp measurable_update').aemeasurable)]
  exact TauCeti.lintegral_pi_update R.ν hf i

theorem Rect.average (R : Rect n) (i : Fin n) {f : Space n → ℝ}
    (hf : Measurable f) (hi : Integrable f R.μ) :
    (∫ x, ∫ t, f (Function.update x i t) ∂R.ν i ∂R.μ) = ∫ x, f x ∂R.μ := by
  have h := R.resample i
  exact (integral_prod _ ((h.integrable_comp hf.aestronglyMeasurable).2 hi)).symm.trans
    (transfer h hf)

end Midpoint
