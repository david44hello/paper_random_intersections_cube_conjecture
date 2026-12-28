-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.StripCells

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

/-- The variance estimate of Theorem 11.1. The use of just one side of each
strip permits a fixed numerical lower bound on the variance sum. -/
theorem slice_bound : SliceBound := by
  refine ⟨1/100,1/2000000,by norm_num,by norm_num,?_⟩
  intro n hn K hK hq hu hc hp hp'
  have h : Inside K := ⟨hK,hq,hu⟩
  obtain ⟨t,ht⟩ := choose_quartiles h (by linarith)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hv := V_nonneg K
  by_cases hR : 9/10 ≤ (Face.μ n).real (quartBox t)
  · have he := disjoint_energy h hc ht hR
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 16*(n:ℝ))] at he
    have hk : 1/1000000 * widthLoss t / (n:ℝ)^2 ≤ V K := by
      rw [div_le_iff₀ (by positivity)]
      linarith [widthLoss_nonneg ht]
    have hh := quartile_dichotomy hn' hp.le hv (by norm_num : (0:ℝ) < 1/1000000)
      (loss_le_widthLoss h ht) hk
    norm_num at hh
    exact hh
  · have hm := mass_box_lower h ht
    have hh : (1:ℝ)/100 ≤ Real.sqrt (n * V K) := by linarith
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) hh 2
    rw [Real.sq_sqrt (by positivity)] at he
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 1/2000000)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hn']
    nlinarith

theorem quartiles_of_exception (he : ExceptionalBound 4) : Quartiles :=
  quartiles_of_bounds slice_bound he

theorem higher_of_exception (he : ExceptionalBound 10) : HigherMomentRange :=
  higher_of_bounds slice_bound he

end Midpoint
