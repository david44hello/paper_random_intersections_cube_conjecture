-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

theorem entropy_log {n : ℕ} {p : Density n} (hc : Continuous p) (hs : HasCompactSupport p)
    (hn : ∀ x, 0 ≤ p x) :
    Integrable (fun x => Real.log (p x)) (law p) ∧
    (∫ x, Real.log (p x) ∂law p) = -entropy p ∧
    (∀ᵐ x ∂law p, 0 < p x) := by
  have hm : Measurable (fun x => ENNReal.ofReal (p x)) :=
    hc.measurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (p x)).toReal • Real.log (p x)) =
      fun x => p x * Real.log (p x) := by
    funext x
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul]
  have hc' : Continuous (fun x => p x * Real.log (p x)) :=
    Real.continuous_mul_log.comp hc
  have hs' : HasCompactSupport (fun x => p x * Real.log (p x)) :=
    HasCompactSupport.of_support_subset_isCompact hs fun x hx =>
      subset_tsupport p (mul_ne_zero_iff.mp hx).1
  refine ⟨?_, ?_, ?_⟩
  · rw [law, integrable_withDensity_iff_integrable_smul' hm ht, he]
    exact hc'.integrable_of_hasCompactSupport hs'
  · rw [law, integral_withDensity_eq_integral_toReal_smul hm ht, he, entropy, neg_neg]
  · rw [law, ae_withDensity_iff hm]
    filter_upwards with x hx
    exact ENNReal.ofReal_pos.mp (pos_of_ne_zero hx)

end Midpoint
