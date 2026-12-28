-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorWeight
public import Midpoint.Support.CubeLocal.Proofs.DirectFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped NNReal
variable {n m : ℕ}

theorem half_shrink {g : Space n → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    (∫ x, g ((2:ℝ)⁻¹ • x) ∂Face.μ n) ≤ 2^n * ∫ x, g x ∂Face.μ n := by
  let G := (cube n).indicator g
  have hm := (cube_body n).compact.measurableSet
  have hi : Integrable G :=
    (integrable_indicator_iff hm).mpr (hg.continuousOn.integrableOn_compact (cube_body n).compact)
  have h := setIntegral_le_integral (s := cube n)
    (hi.comp_smul (by norm_num : (2:ℝ)⁻¹ ≠ 0))
    (ae_of_all _ fun x => indicator_nonneg (fun y _ => hp y) _)
  have hv := Measure.integral_comp_smul_of_nonneg volume G (2:ℝ)⁻¹ (hR := by norm_num)
  have he : (∫ x in cube n, G ((2:ℝ)⁻¹ • x)) = ∫ x in cube n, g ((2:ℝ)⁻¹ • x) := by
    apply setIntegral_congr_fun hm
    intro x hx
    refine indicator_of_mem (cube_mem.mpr fun i => ?_) _
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [cube_mem.mp hx i]
  change (∫ x in cube n, G ((2:ℝ)⁻¹ • x)) ≤ ∫ x, G ((2:ℝ)⁻¹ • x) at h
  rw [he,hv,smul_eq_mul,show Module.finrank ℝ (Space n) = n by simp [Space]] at h
  simp only [G,integral_indicator hm,inv_pow,inv_inv] at h
  rw [← face_E,← face_E,RadialGap.E,RadialGap.E,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h measureReal_nonneg

def shrinkFactor (n : ℕ) : ℝ := (1+2*2^n)*12375000

theorem shrinkFactor_pos (n : ℕ) : 0 < shrinkFactor n := by unfold shrinkFactor; positivity

theorem face_shrink_moment {f : Space n → ℝ} {k : ℝ≥0} {δ : ℝ}
    (hc : ConvexOn ℝ (cube n) f) (hl : LipschitzWith k f) (hz : f 0 = 0)
    (ho : Face.Osc f δ) :
    (∫ x, f x ∂Face.μ n) ≤ shrinkFactor n * Face.L f := by
  have he := Face.face_estimates hc hl.lipschitzOnWith ho (Face.cheegerBase n)
    (Face.cheegerSquare n) (Face.cheegerClip n)
  let a := ∫ x, f x ∂Face.μ n
  let g := fun x => |Face.error f x|
  have hg : Continuous g := by
    have hh := hl.continuous
    unfold g Face.error
    fun_prop
  have hu (x : Space n) (hx : x ∈ cube n) :
      a ≤ g x + 2*g ((2:ℝ)⁻¹ • x) := by
    have ht := hc.2 hx (show (0 : Space n) ∈ cube n by exact cube_mem.mpr (by simp))
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [hz,smul_zero,add_zero,smul_eq_mul,mul_zero] at ht
    have hv : Face.error f ((2:ℝ)⁻¹ • x) =
        f ((2:ℝ)⁻¹ • x) - a - 2⁻¹ * (∑ i, Face.β f i*x i) := by
      simp only [Face.error,a,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      simp_rw [mul_left_comm (Face.β f _) (2:ℝ)⁻¹]
    unfold g
    rw [hv]
    have hb := le_abs_self (Face.error f x)
    have hd := neg_le_abs (f ((2:ℝ)⁻¹ • x) - a - 2⁻¹*(∑ i, Face.β f i*x i))
    change f x - a - (∑ i, Face.β f i*x i) ≤ |Face.error f x| at hb
    linarith only [hb,hd,ht]
  have hu' := Face.mono (continuous_const (y := a)) (by fun_prop) hu
  rw [integral_const,probReal_univ,one_smul,integral_add (Face.int hg)
    (Face.int (by fun_prop)),integral_const_mul] at hu'
  have hb : (∫ x, g x ∂Face.μ n) ≤ 12375000 * Face.L f :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => Face.len_nn _)).trans he.first
  have hd := half_shrink hg (fun _ => abs_nonneg _)
  refine hu'.trans ?_
  unfold shrinkFactor
  linarith only [hd,mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 1+2*2^n)]

end Midpoint
