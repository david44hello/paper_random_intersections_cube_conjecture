-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MidpointNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def adjointAvg (g : ℝ → ℝ) (x : ℝ) :=
  ∫ y, g ((x+y)/2) ∂Face.marginal

theorem adjoint_unit {g : ℝ → ℝ} (hg : UnitTest g) : UnitTest (adjointAvg g) :=
  (hg.comp (show Measurable scalarMid by unfold scalarMid; fun_prop)).avg

def DualNorm (k : ℕ) (even : Prop) : Prop :=
  ∀ g : ℝ → ℝ, UnitTest g → (even → ∀ t, g (-t) = g t) →
    (∫ x, adjointAvg g x ^ k ∂Face.marginal) ≤
      (Real.sqrt (∫ z, g (scalarMid z) ^ 2 ∂paired)) ^ k

theorem scalar_of_dual {q : ℝ} {k : ℕ} {even : Prop}
    (hk : 0 < k) (hp : Real.HolderConjugate q k) (hd : DualNorm k even) :
    ScalarNorm q even := by
  intro f g hf hg he
  have hh := adjoint_unit hg
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Face.marginal) hp
    (f := f) (g := adjointAvg g) (ae_of_all _ hf.lo) (ae_of_all _ hh.lo)
    (MemLp.of_bound hf.meas.aestronglyMeasurable 1
      (ae_of_all _ fun t => by simpa using hf.abs t))
    (MemLp.of_bound hh.meas.aestronglyMeasurable 1
      (ae_of_all _ fun t => by simpa using hh.abs t))
  have hm : Measurable scalarMid := by unfold scalarMid; fun_prop
  have hi := (hf.comp (measurable_fst (β := ℝ))).mul (hg.comp hm)
  have hi' : Integrable (fun z : ℝ × ℝ => f z.1 * g (scalarMid z))
      (Face.marginal.prod Face.marginal) := hi.int
  have h₁ : (∫ z, f z.1 ^ q ∂paired) = ∫ x, f x ^ q ∂Face.marginal :=
    transfer measurePreserving_fst (hf.meas.pow_const q)
  rw [h₁]
  simp_rw [Real.rpow_two]
  have h₂ : (∫ z, f z.1 * g (scalarMid z) ∂paired) =
      ∫ x, f x * adjointAvg g x ∂Face.marginal := by
    rw [paired, integral_prod _ hi']
    simp_rw [integral_const_mul]
    rfl
  rw [h₂]
  simp_rw [Real.rpow_natCast,one_div] at hl
  apply hl.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _) _)
  rw [← one_div (2:ℝ), ← Real.sqrt_eq_rpow]
  have hv : (0:ℝ) < k := by exact_mod_cast hk
  refine (Real.rpow_le_rpow (integral_nonneg fun x => pow_nonneg (hh.lo x) k)
    (hd g hg he) (inv_nonneg.mpr hv.le)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (Real.sqrt_nonneg _),mul_inv_cancel₀ hv.ne',Real.rpow_one]

theorem norm_of_dual (h : DualNorm 3 False) (he : DualNorm 5 True) : midpointNorm := by
  refine midpoint_of_scalars (scalar_of_dual (by decide) ?_ h) (scalar_of_dual (by decide) ?_ he)
  · exact ⟨by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num⟩

end Midpoint
