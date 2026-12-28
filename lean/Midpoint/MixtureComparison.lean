-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.GainConstants

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {a δ ε κ η : ℝ}

theorem GainConstants.range (h : GainConstants a δ ε κ η) (hK : Inside K)
    (hp : loss K ≤ δ*η) (i : Fin n) :
    loss K ≤ δ/2 ∧ loss K ≤ η ∧ shortProb K i δ ≤ η := by
  have hd := h.sizes.pos
  have hd' := h.sizes.small
  have ht := h.eta
  refine ⟨hp.trans ?_,hp.trans ?_,?_⟩
  · nlinarith [h.tiny]
  · nlinarith
  exact (mul_le_mul_iff_right₀ hd).mp ((B_lower_mass hK i hd).trans hp)

theorem gain_covers (h : GainConstants a δ ε κ η) (hK : Inside K)
    (hp : loss K ≤ δ*η) (i : Fin n) :
    (1-loss K)^2 * (δ^2/4/10000*variance (uniform K) (B K i) + 2*lengthPenalty K i) ≤
      ∫ s, basePay K i a δ ε s ∂centers n := by
  obtain ⟨hp₁,hp₂,hp₃⟩ := h.range hK hp i
  have hδ := h.sizes.small
  have hd := h.sizes.pos
  have hsmall : loss K ≤ 1/4 := by linarith
  have hd₀ : 0 ≤ 1-loss K := by linarith
  have h₀ := loss_nonneg hK.sub
  have hf := farWeight_nonneg hK i a δ
  have hn := nearVar_nonneg K i δ
  have ht := shortSide_le hK i hsmall h.cutoff.2 hδ
  have hu : 0 ≤ shortProb K i δ := measureReal_nonneg
  have hγ : 0 ≤ δ^2/4 := by positivity
  have h₁ := near_absorb h.large hn hf h₀ hu hp₂ hp₃ ht (longMean_sq hK i δ)
    (longZ_second hK i δ) h.tiny h.small
  have h₂ := far_absorb (P := farPenalty K i a δ)
    (by linarith : 3/4 ≤ 1-loss K) hγ hf h.sizes.eps.le h.eps ht
  have h₃ := joint_absorb hd₀ (sub_le_self _ h₀) hγ
    (by nlinarith [pow_le_pow_left₀ hd.le hδ 2]) hf hn
    (D_nonneg h.cutoff.1.le (h.cutoff.2.trans (by norm_num))) h.log
    (variance_total hK i h.cutoff.2 hδ hsmall)
    (penalty_total hK i h.cutoff hδ (by linarith))
  rw [basePay_formula hK,nearSum,farSum]
  linarith only [h₁,h₂,h₃]

theorem quantitative_gain : QuantitativeGain := by
  obtain ⟨a,δ,ε,κ,η,h⟩ := choose_gain_constants
  have hs := h.sizes
  have hd := hs.pos
  have ht := h.eta
  have hb := badFactor_pos hs h.cutoff.1
  refine ⟨δ*η,δ^2/4/10000,2*badFactor a δ,κ,by positivity,by positivity,by positivity,hs.kap,?_⟩
  intro n _ K hK hp i
  have h₁ := basePay_total hK i hs h.cutoff.1 (h.range hK hp i).1
  have h₂ := gain_covers h hK hp i
  have hp' := sub_pos.mpr (loss_lt_one hK.body)
  rw [badVariance,le_div_iff₀ (by positivity)]
  have he : (badCost (B K i) (lengthError K i) κ / (1-loss K)^2)*(1-loss K)^2 =
      badCost (B K i) (lengthError K i) κ := div_mul_cancel₀ _ (by positivity)
  linarith only [h₁,h₂,congrArg (fun v => badFactor a δ * v) he]

theorem section_comparison : SectionComparison := section_from_gains quantitative_gain

theorem mixtures : Mixtures := mixtures_from_section section_comparison

theorem quartiles : Quartiles := quartiles_from_section section_comparison

theorem higher_moment_range : HigherMomentRange := higher_from_section section_comparison

end Midpoint
