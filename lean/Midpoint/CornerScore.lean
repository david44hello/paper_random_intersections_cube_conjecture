-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerWeights
public import Midpoint.CornerBox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ}

def momentTerm (x : ℝ) := 3*x^2 - 1

@[fun_prop] theorem momentTerm_cont : Continuous momentTerm := by unfold momentTerm; fun_prop

theorem momentTerm_avg : (∫ x, momentTerm x ∂Face.marginal) = 0 := by
  rw [Face.marginal,integral_smul_measure,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  unfold momentTerm
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    integral_pow,intervalIntegral.integral_const]
  · norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem momentTerm_edge {x a : ℝ} (hx : 1-|x| ∈ Icc (0:ℝ) a) :
    |momentTerm x - 2| ≤ 6*a := by
  have hx₁ : |x| ≤ 1 := by linarith [hx.1]
  unfold momentTerm
  refine abs_le.mpr ⟨?_,?_⟩
  · nlinarith [sq_nonneg (1-|x|), sq_abs x,hx.2]
  · nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx₁ 2, sq_abs x, hx.1,hx.2]

theorem firstOrder_cut (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    |firstOrder (cut i j a) - a^2/2| ≤ 3*a^3 := by
  have hμ : (Face.μ n).real (hole i j a) = a^2/4 :=
    (mass_hole (cut_body i j ha') (cut_sub i j a)).trans (cut_loss _ _ hij ha.le ha')
  have he : score (n := n) = fun x => (∑ k, momentTerm (x k)) - 2 := by
    ext x
    simp [score,sqNorm,momentTerm,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hi : Integrable (fun x : Space n => ∑ k, momentTerm (x k)) (Face.μ n) :=
    Face.int (by fun_prop)
  have hj : Integrable (fun x : Space n => momentTerm (x i)+momentTerm (x j)) (Face.μ n) :=
    Face.int (by fun_prop)
  have hh : firstOrder (cut i j a) - a^2/2 =
      ∫ x in hole i j a, momentTerm (x i)+momentTerm (x j)-4 ∂Face.μ n := by
    change (∫ x in hole i j a, score x ∂Face.μ n) - _ = _
    rw [he,integral_sub hi.integrableOn (integrable_const _),
      sum_hole i j hij a momentTerm_cont momentTerm_avg,
      integral_sub hj.integrableOn (integrable_const _),setIntegral_const,setIntegral_const,
      hμ,smul_eq_mul,smul_eq_mul]
    ring
  rw [hh,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := 12*a) ?_) ?_
  · filter_upwards [ae_restrict_mem (hole_meas i j a)] with x hx
    obtain ⟨h₁,h₂,_⟩ := hole_edges ha' hx
    rw [Real.norm_eq_abs]
    obtain ⟨h₃,h₄⟩ := abs_le.mp (momentTerm_edge h₁)
    obtain ⟨h₅,h₆⟩ := abs_le.mp (momentTerm_edge h₂)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [measureReal_restrict_apply_univ,hμ]; exact le_of_eq (by ring)

end Midpoint
