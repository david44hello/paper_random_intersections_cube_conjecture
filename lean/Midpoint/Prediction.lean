-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LineCorrelation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open Matrix
variable {n : ℕ} {K T : Set (Space n)} {i : Fin n}

theorem body_cont_int (hK : Body K) {f : Density n} (hf : Continuous f) :
    Integrable f (uniform K) := by
  rw [uniform_restrict hK]
  exact (hf.continuousOn.integrableOn_compact hK.compact).smul_measure
    (ENNReal.inv_ne_top.mpr (by
      intro he
      have h := hK.vol_pos
      simp [vol,Measure.real,he] at h))

theorem FreeExtension.corr (h : FreeExtension K T i) (Y : Space n →ₗ[ℝ] ℝ)
    (he : ∀ x t, Y (Function.update x i t) = Y x) :
    |∫ x, x i*Y x ∂uniform K| ≤
      Real.sqrt (∫ x, Y x^2 ∂uniform K) * (2000 * (1-ratioMass K T)^(3/4:ℝ)) := by
  let v := ∫ x, Y x^2 ∂uniform K
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  rcases hv.eq_or_lt with hz|hp
  · have hi := body_cont_int h.body (Y.continuous_of_finiteDimensional.pow 2)
    have ha : (fun x => Y x^2) =ᵐ[uniform K] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mp hz.symm
    have ht : (fun x : Space n => x i * Y x) =ᵐ[uniform K] fun _ => 0 := by
      filter_upwards [ha] with x hx
      have hx' : Y x ^ 2 = 0 := hx
      rw [sq_eq_zero_iff.mp hx',mul_zero]
    change |∫ x, x i*Y x ∂uniform K| ≤ Real.sqrt v * _
    rw [integral_congr_ae ht,integral_zero,abs_zero,← hz,Real.sqrt_zero,zero_mul]
  let σ := Real.sqrt v
  have hs : 0 < σ := Real.sqrt_pos.mpr hp
  let L := σ⁻¹ • Y
  have hh x : L x = σ⁻¹ * Y x := rfl
  have hl : (∫ x, L x^2 ∂uniform K) = 1 := by
    simp_rw [hh,mul_pow]
    rw [integral_const_mul,inv_pow,show σ^2 = v from Real.sq_sqrt hv]
    exact inv_mul_cancel₀ hp.ne'
  have ht := h.corr_unit L (by intro x t; rw [hh,he,hh]) hl
  simp_rw [hh,mul_left_comm _ σ⁻¹] at ht
  rw [integral_const_mul,abs_mul,abs_of_pos (inv_pos.mpr hs)] at ht
  exact (inv_mul_le_iff₀ hs).mp ht

theorem FreeExtension.predict (h : FreeExtension K T i) (Y : Space n →ₗ[ℝ] ℝ)
    (he : ∀ x t, Y (Function.update x i t) = Y x) :
    3 * (∫ x, (x i)^2 ∂uniform K) - 3 * (∫ x, (x i + Y x)^2 ∂uniform K) ≤
      12000000 * (1-ratioMass K T)^(3/2:ℝ) := by
  have hc := Y.continuous_of_finiteDimensional
  have h₁ : Integrable (fun x : Space n => x i ^ 2) (uniform K) := body_cont_int h.body ((continuous_apply i).pow 2)
  have h₂ : Integrable (fun x => Y x ^ 2) (uniform K) := body_cont_int h.body (hc.pow 2)
  have h₃ : Integrable (fun x : Space n => x i * Y x) (uniform K) := body_cont_int h.body ((continuous_apply i).mul hc)
  have hi : (∫ x, (x i + Y x)^2 ∂uniform K) =
      (∫ x, (x i)^2 ∂uniform K) + 2 * (∫ x, x i * Y x ∂uniform K) + ∫ x, Y x ^ 2 ∂uniform K := by
    simp_rw [show ∀ x : Space n, (x i + Y x)^2 = (x i)^2 + 2*(x i*Y x) + Y x^2 by intro; ring]
    rw [integral_add (f := fun x => (x i)^2 + 2*(x i*Y x))
        (h₁.add (h₃.const_mul _)) h₂,integral_add h₁ (h₃.const_mul _), integral_const_mul]
  have hv : 0 ≤ ∫ x, Y x^2 ∂uniform K := integral_nonneg fun _ => sq_nonneg _
  have hp := sub_nonneg.mpr h.range.2
  have ha : ((1-ratioMass K T)^(3/4:ℝ))^2 = (1-ratioMass K T)^(3/2:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_mul hp,show (3/4:ℝ)*2 = 3/2 by norm_num]
  have hs := sq_nonneg (Real.sqrt (∫ x, Y x^2 ∂uniform K)-2000*(1-ratioMass K T)^(3/4:ℝ))
  rw [sub_sq,Real.sq_sqrt hv,mul_pow,ha] at hs
  linarith only [hi,hs,(abs_le.mp (h.corr Y he)).1]

end Midpoint
