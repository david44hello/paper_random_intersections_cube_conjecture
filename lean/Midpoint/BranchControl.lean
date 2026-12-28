-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Branches
public import Midpoint.PrimitiveGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem even_control {g : ℝ → ℝ} (hg : UnitTest g) :
    EvenControl (centeredPart g) (Real.sqrt (energySeg (slopeEven g))) := by
  have he := slope_even_bdd hg
  have hh : ∀ x ∈ Icc (0:ℝ) 1, centeredPart g x =
      primSeg (slopeEven g) x - ∫ t, (1-t)*slopeEven g t ∂seg := by
    intro x hx
    rw [centeredPart, (slope_integrals hg hx).1,pairMass_formula hg]
    ring
  refine ⟨centered_bdd hg,Real.sqrt_nonneg _,?_,?_,?_⟩
  · unfold centeredPart
    rw [integral_sub (evenPart_unit hg).int (integrable_const _),integral_const,probReal_univ,
      one_smul,pairMass,sub_self]
  · rw [Real.sq_sqrt (energySeg_nonneg _)]
    exact (integral_congr_ae (seg_ae.mono (fun x hx =>
      congrArg (fun v => v^2) (hh x hx)))).trans_le (even_gap he.meas he.bound)
  · filter_upwards [seg_ae_open] with x hx
    rw [hh x (Ioo_subset_Icc_self hx), Real.sq_sqrt (energySeg_nonneg _)]
    exact (even_point he.meas he.bound hx.1.le hx.2).trans
      (mul_le_mul_of_nonneg_right (log_ceiling hx.1.le hx.2).2 (energySeg_nonneg _))

end Midpoint
