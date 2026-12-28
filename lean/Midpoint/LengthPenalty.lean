-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.JensenPivot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

def lengthPenalty (K : Set (Space n)) (i : Fin n) :=
  (∫ x, B K i x * remainder ((B K i x / meanLength K i)^2) ∂Face.μ n) / (1-loss K)

theorem penalty_algebra (b : ℝ) {m : ℝ} (hm : 0 < m) :
    b * remainder ((b/m)^2) = b^3/m^2 - b - 2*mulLog b + (2*Real.log m)*b := by
  by_cases hb : b = 0
  · simp [hb, mulLog]
  rw [remainder,Real.log_pow,Real.log_div hb hm.ne',mulLog]
  push_cast
  field_simp
  ring

theorem length_pos (hK : Inside K) (i : Fin n) : 0 < meanLength K i :=
  (sub_pos.mpr (loss_lt_one hK.body)).trans_le (meanLength_range hK i).1

theorem penalty_formula (hK : Inside K) (i : Fin n) :
    lengthPenalty K i =
      (lineCube K i / (1-loss K)) / meanLength K i ^ 2 - 1 -
        2*(∫ x, mulLog (B K i x) ∂Face.μ n)/(1-loss K) + 2*Real.log (meanLength K i) := by
  have hi := B_unit hK i
  have hj := hi.int (μ := Face.μ n)
  have hk := hi.log_int (μ := Face.μ n)
  let m := meanLength K i
  have hv : Integrable (fun x => B K i x^3/m^2) (Face.μ n) := (hi.natpow 3).int.div_const _
  have he : Integrable (fun x => B K i x^3/m^2 - B K i x) (Face.μ n) := hv.sub hj
  have hh : Integrable (fun x => B K i x^3/m^2 - B K i x - 2*mulLog (B K i x)) (Face.μ n) :=
    he.sub (hk.const_mul _)
  have hd := sub_pos.mpr (loss_lt_one hK.body)
  have hm : 0 < m := length_pos hK i
  change (∫ x, B K i x * remainder ((B K i x / m)^2) ∂Face.μ n)/(1-loss K) = _
  simp_rw [fun x => penalty_algebra (B K i x) hm]
  rw [integral_add hh (hj.const_mul _),integral_sub he (hk.const_mul _),integral_sub hv hj,
    integral_div,integral_const_mul,integral_const_mul,B_mean hK,lineCube,retention_inside hK]
  change _ = _ / m^2 - 1 - _ + 2 * Real.log m
  field_simp

theorem length_penalty_bound (hK : Inside K) (i : Fin n) :
    (varianceGain K i + 2 * infoGain K i)/(1-loss K)^2 - 2 * lengthPenalty K i ≤
      conditionalGain K i := by
  have hd := sub_pos.mpr (loss_lt_one hK.body)
  have hm := length_pos hK i
  have ha : 0 < lineCube K i / (1-loss K) := by
    have h := (lineCube_bounds hK.body.compact.measurableSet i).1
    rw [mass_loss hK.body hK.sub] at h
    exact div_pos ((pow_pos hd _).trans_le h) hd
  have hl := Real.log_le_sub_one_of_pos (div_pos ha (pow_pos hm 2))
  rw [Real.log_div ha.ne' (by positivity),Real.log_pow] at hl
  push_cast at hl
  rw [varianceGain,infoGain,productLog_total hK,penalty_formula hK,conditionalGain,
    pivotLog,mass_loss hK.body hK.sub]
  have he : (2*(1-loss K)*(∫ x, mulLog (B K i x) ∂Face.μ n))/(1-loss K)^2 =
      2*(∫ x, mulLog (B K i x) ∂Face.μ n)/(1-loss K) := by field_simp
  rw [← he]
  linear_combination 2 * hl

/-- The one-coordinate estimate proved by `quantitative_gain` in MixtureComparison.lean. -/
def QuantitativeGain : Prop :=
  ∃ r a C κ : ℝ, 0 < r ∧ 0 < a ∧ 0 < C ∧ 0 < κ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Inside K → loss K ≤ r → ∀ i : Fin n,
      a * variance (uniform K) (B K i) - C * badVariance K κ i + 2 * lengthPenalty K i ≤
        (varianceGain K i + 2 * infoGain K i)/(1-loss K)^2

theorem section_from_gains (h : QuantitativeGain) : SectionComparison := by
  obtain ⟨r,a,C,κ,hr,ha,hc,hk,h⟩ := h
  refine ⟨r,a,C,κ,hr,ha,hc,hk,?_⟩
  intro n hn K hK hp
  refine le_trans ?_ (deficit_decomposition hn hK)
  rw [V,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (le_sub_iff_add_le.mpr (h n hn K hK hp i)).trans (length_penalty_bound hK i)

end Midpoint
