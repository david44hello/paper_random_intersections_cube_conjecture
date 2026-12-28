-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LineMoment
public import Midpoint.CoordinateEntropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open Matrix
variable {n : ℕ} {K : Set (Space n)}

def pivotLog (K : Set (Space n)) (i : Fin n) :=
  Real.log (lineCube K i / (Face.μ n).real K)

theorem logdet_pivots (hK : MeasurableSet K) (hp : 0 < (Face.μ n).real K) :
    ∑ i, pivotLog K i ≤ Real.log (eventMatrix K).det := by
  obtain ⟨A,_,hA,v,hv,he,hd⟩ := unit_ldl _ (event_pos hp)
  rw [hd,Real.log_prod (fun i _ => (hv i).ne')]
  apply Finset.sum_le_sum
  intro i _
  have h₁ : 0 < lineCube K i := lt_of_lt_of_le (pow_pos hp _) (lineCube_bounds hK i).1
  apply Real.log_le_log (div_pos h₁ hp)
  have h₂ := lineCube_le hK (u := A i) (hA i)
  have h₃ : A i ⬝ᵥ (eventMatrix K *ᵥ A i) = v i := by
    have hh := congrArg (fun M : Mat n => M i i) he
    rw [dotProduct_mulVec]
    simpa [Matrix.mul_apply,dotProduct,vecMul] using hh
  rw [event_quadratic] at h₃
  rw [← h₃]
  field_simp
  exact h₂

theorem G_event (hK : Body K) (hq : K ⊆ cube n) :
    G K = 2 * Real.log ((Face.μ n).real K) - Real.log (eventMatrix K).det := by
  have h₁₂ : Real.log (12:ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [G,h₁₂,mass_loss hK hq,loss,sub_sub_cancel,Real.log_div hK.vol_pos.ne' (by positivity),
    Real.log_pow,event_cov hK hq,Matrix.det_smul,Fintype.card_fin,
    Real.log_mul (by positivity) (RadialGap.cov_posDef hK).det_pos.ne',Real.log_pow]
  ring

theorem origin_line {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    (∫ t in Icc (-b) b, t ∂Face.marginal) = 0 ∧
    (∫ t in Icc (-b) b, t*t ∂Face.marginal) = b^3/3 := by
  have hs : Icc (-b) b ⊆ Icc (-1) 1 := Icc_subset_Icc (neg_le_neg hb.2) hb.2
  rw [Face.marginal,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hs,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul,smul_eq_mul,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hb.1),
    ← intervalIntegral.integral_of_le (neg_le_self hb.1),integral_id]
  simp_rw [← sq]
  rw [integral_pow]
  push_cast
  constructor <;> ring

theorem inside_line_entry (hK : Inside K) (i j : Fin n) (x : Space n) :
    (∫ t in lineSet K i x, t * Function.update x i t j ∂Face.marginal) =
      if i = j then (B K i x)^3/3 else 0 := by
  obtain ⟨hb,h⟩ := hK.shape i x
  rcases h with ⟨he,hz⟩|he
  · simp [he,hz]
  rw [he]
  split
  · rename_i h; subst j
    simp_rw [Function.update_self]
    exact (origin_line hb).2
  rename_i h
  simp_rw [Function.update_of_ne (Ne.symm h)]
  rw [integral_mul_const,(origin_line hb).1,zero_mul]

theorem inside_event (hK : Inside K) :
    eventMatrix K = Matrix.diagonal (fun i => lineCube K i / (Face.μ n).real K) := by
  ext i j
  let f := fun x : Space n => x i * x j
  have hc : Continuous f := by unfold f; fun_prop
  have hm := hK.body.compact.measurableSet
  have he (x : Space n) : (∫ t, K.indicator f (Function.update x i t) ∂Face.marginal) =
      if i=j then (B K i x)^3/3 else 0 := by
    have hh : (fun t => K.indicator f (Function.update x i t)) =
        (lineSet K i x).indicator (fun t => t * Function.update x i t j) := by
      ext t
      by_cases h : Function.update x i t ∈ K <;> simp [indicator,h,lineSet,f]
    rw [hh,integral_indicator (show MeasurableSet (lineSet K i x) from
      hm.preimage (measurable_update x)),inside_line_entry hK]
  rw [eventMatrix,Matrix.of_apply,Matrix.diagonal_apply]
  change 3 / (Face.μ n).real K * (∫ x in K, f x ∂Face.μ n) = _
  rw [← integral_indicator hm,← show (∫ x, ∫ t, K.indicator f (Function.update x i t)
      ∂Face.marginal ∂Face.μ n) = ∫ x, K.indicator f x ∂Face.μ n from
        refresh_integral i (hc.measurable.indicator hm) ((Face.int hc).indicator hm)]
  simp_rw [he]
  by_cases h : i = j
  · subst j
    simp only [ite_true,lineCube,retention_inside hK,integral_div]
    ring
  simp [h]

theorem inside_G (hK : Inside K) :
    G K = 2 * Real.log (1-loss K) - ∑ i, pivotLog K i := by
  rw [G_event hK.body hK.sub,inside_event hK,Matrix.det_diagonal]
  have hp : 0 < (Face.μ n).real K := by rw [mass_loss hK.body hK.sub]; exact sub_pos.mpr (loss_lt_one hK.body)
  rw [Real.log_prod (fun i _ => (div_pos ((pow_pos hp _).trans_le
    (lineCube_bounds hK.body.compact.measurableSet i).1) hp).ne')]
  unfold pivotLog
  rw [mass_loss hK.body hK.sub]

end Midpoint
