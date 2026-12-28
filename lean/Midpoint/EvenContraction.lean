-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.NearScatter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {f : Density n}

theorem interpolation_five (hf : UnitTest f) :
    (∫ x, f x ^ (5/4:ℝ) ∂Face.μ n)^(8/5:ℝ) ≤
      3/5*(∫ x, f x ∂Face.μ n)^2 + 2/5*(∫ x, f x^2 ∂Face.μ n) := by
  have h₁ := hf.rpow (by norm_num : (0:ℝ) ≤ 3/4)
  have h₂ := hf.rpow (by norm_num : (0:ℝ) ≤ 1/2)
  have hp : Real.HolderConjugate (4/3) 4 := ⟨by norm_num,by norm_num,by norm_num⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Face.μ n) hp
    (f := fun x => f x^(3/4:ℝ)) (g := fun x => f x^(1/2:ℝ))
    (ae_of_all _ h₁.lo) (ae_of_all _ h₂.lo)
    (MemLp.of_bound h₁.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using h₁.abs x))
    (MemLp.of_bound h₂.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using h₂.abs x))
  have he (x) : f x ^ (3/4:ℝ) * f x ^ (1/2:ℝ) = f x ^ (5/4:ℝ) := by
    rw [← Real.rpow_add_of_nonneg (hf.lo _) (by norm_num) (by norm_num)]
    norm_num
  simp_rw [he,← Real.rpow_mul (hf.lo _),show (3/4:ℝ)*(4/3)=1 by norm_num,
    Real.rpow_one,show (1/2:ℝ)*4=2 by norm_num,Real.rpow_two] at h
  have hm : 0 ≤ ∫ x, f x ∂Face.μ n := integral_nonneg hf.lo
  have hv : 0 ≤ ∫ x, f x^2 ∂Face.μ n := integral_nonneg fun _ => sq_nonneg _
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _)
    h (by norm_num : (0:ℝ) ≤ 8/5)).trans ?_
  have h' := Real.geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num : (0:ℝ) ≤ 2/5)
    (sq_nonneg (∫ x, f x ∂Face.μ n)) hv (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hm,← Real.rpow_mul hv]
  rw [← Real.rpow_natCast_mul hm] at h'
  norm_num at h' ⊢
  exact h'

theorem even_second_moment (hf : UnitTest f) (hs : SignTest f) :
    (∫ s, midpointAverage f s ^ 2 ∂centers n) ≤
      3/5*(∫ x, f x ∂Face.μ n)^2 + 2/5*(∫ x, f x^2 ∂Face.μ n) := by
  have hg := unit_average hf
  have h := even_pair_norm n _ _ hf hg (fun _ => average_sign_test hf.meas hs)
  have h₁ : (∫ z, f z.1 ^ (5/4:ℝ) ∂onPair n) = ∫ x, f x ^ (5/4:ℝ) ∂Face.μ n :=
    transfer measurePreserving_fst (hf.meas.pow_const _)
  rw [pair_mid_avg hf hg,pair_mid_square hg,h₁,show ((5/4:ℝ)⁻¹) = 4/5 by norm_num,
    ← one_div (2:ℝ),← Real.sqrt_eq_rpow] at h
  simp_rw [← sq] at h
  let a := ∫ s, midpointAverage f s ^ 2 ∂centers n
  let b := (∫ x, f x ^ (5/4:ℝ) ∂Face.μ n) ^ (4/5:ℝ)
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  refine le_trans ?_ (interpolation_five hf)
  rw [show (8/5:ℝ) = 4/5*2 by norm_num,Real.rpow_mul
    (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _),Real.rpow_two]
  change a ≤ b^2
  nlinarith only [h,sq_nonneg (b-Real.sqrt a),Real.sq_sqrt ha]

theorem avg_preserves_mean (hf : UnitTest f) :
    (∫ s, midpointAverage f s ∂centers n) = ∫ x, f x ∂Face.μ n := by
  have h : UnitTest (fun _ : Space n => (1:ℝ)) := ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩
  have he := pair_mid_avg hf h
  simp only [mul_one] at he
  exact he.symm.trans (transfer measurePreserving_fst hf.meas)

theorem even_contraction (hf : UnitTest f) (hs : SignTest f) :
    variance (centers n) (midpointAverage f) ≤ 2/5 * variance (Face.μ n) f := by
  have hg := unit_average hf
  have hf₂ : MemLp f 2 (Face.μ n) := MemLp.of_bound hf.meas.aestronglyMeasurable 1
    (ae_of_all _ fun x => by simpa using hf.abs x)
  have hg₂ : MemLp (midpointAverage f) 2 (centers n) :=
    MemLp.of_bound hg.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using hg.abs x)
  rw [variance,variance,← ProbabilityTheory.variance_eq_integral hg.meas.aemeasurable,
    ← ProbabilityTheory.variance_eq_integral hf.meas.aemeasurable,
    ProbabilityTheory.variance_eq_sub hg₂,ProbabilityTheory.variance_eq_sub hf₂,avg_preserves_mean hf]
  simp only [Pi.pow_apply]
  linarith only [even_second_moment hf hs]

end Midpoint
