-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Weighted

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def rejectedSecond (K : Set (Space n)) := ∫ s, rejected K s ^ 2 ∂centers n

theorem weighted_error (hn : 0 < n) (hK : Body K) (hq : K ⊆ cube n) {C : ℝ} (hC : 0 < C)
    (h : ∀ H : Set (Space n), Body H → H ⊆ cube n →
      |G H - firstOrder H| ≤ C * loss H ^ 2) :
    |(1 - loss K)^2 * meanG K - 2 * (firstOrder K - M K)| ≤
      (C + 4*(n+1:ℝ)) * rejectedSecond K + 4*(n+1:ℝ)*loss K^2 := by
  obtain ⟨hi,he⟩ := weightedG_avg hn hK hq
  obtain ⟨hj,hf⟩ := fiberScore_avg hK
  rw [← he]
  refine (abs_sub_le _ (∫ s, fiberScore K s ∂centers n) _).trans (add_le_add ?_ ?_)
  · rw [← integral_sub hi hj,← Real.norm_eq_abs,rejectedSecond,← integral_const_mul]
    exact norm_integral_le_of_norm_le ((rejected_sq_int hK).const_mul _)
      (fiber_error hK hq hC h)
  · rw [hf]; exact score_union hK hq

theorem G_scaled_error (hK : Body K) (hq : K ⊆ cube n) {C : ℝ}
    (h : |G K - firstOrder K| ≤ C * loss K ^ 2) :
    |(1-loss K)^2 * G K - firstOrder K| ≤ (C+8*(n+1:ℝ))*loss K^2 := by
  have hp := loss_nonneg hq
  have hp' := loss_lt_one hK
  have hs : (1-loss K)^2 ≤ 1 := by nlinarith
  have he := firstOrder_bound hK hq
  rw [show (1-loss K)^2 * G K - firstOrder K =
    (1-loss K)^2 * (G K - firstOrder K) - (1-(1-loss K)^2)*firstOrder K by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sub_nonneg.mpr hs)]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs).trans h)
    (mul_le_mul (show 1-(1-loss K)^2 ≤ 2 * loss K by nlinarith) he
      (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem scaled_expansion (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Space n), Body K → K ⊆ cube n →
      |(1-loss K)^2 * deficit K - 2*M K| ≤ C * (loss K ^ 2 + rejectedSecond K) := by
  obtain ⟨C,hC,h⟩ := uniform_linearization hn
  refine ⟨2*C+20*(n+1:ℝ),by positivity,?_⟩
  intro K hK hq
  have h₁ := G_scaled_error hK hq (h K hK hq)
  have h₂ := weighted_error hn hK hq hC h
  have h₀ : 0 ≤ rejectedSecond K := integral_nonneg fun _ => sq_nonneg _
  rw [deficit,show (1-loss K)^2 * (2*G K - meanG K) - 2*M K =
    2*((1-loss K)^2*G K - firstOrder K) - ((1-loss K)^2*meanG K-2*(firstOrder K-M K))
      by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [mul_nonneg (show 0 ≤ C+16*(n+1:ℝ) by positivity) h₀]

end Midpoint
