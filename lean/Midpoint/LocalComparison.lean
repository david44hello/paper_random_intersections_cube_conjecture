-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DeficitLinear
public import Midpoint.FaceLocal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem absorb_power {C k p : ℝ} (hc : 0 < C) (hk : 0 < k)
    (hp : 0 < p) (hp' : p < min (1 / Real.exp 1) ((k/C)^4)) :
    C * p^(7/4:ℝ) ≤ k * p^(3/2:ℝ) * Real.log (1/p) := by
  have h₁ : 1 ≤ Real.log (1/p) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    rw [le_div_iff₀ hp,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp (hp'.le.trans (min_le_left _ _))
  have h₂ : p^(1/4:ℝ) ≤ k/C := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [show (1:ℝ)/4 = ((4:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hp.le (by decide : (4:ℕ) ≠ 0)]
    exact hp'.le.trans (min_le_right _ _)
  rw [show (7/4:ℝ) = 1/4 + 3/2 by norm_num,Real.rpow_add hp,← mul_assoc]
  rw [le_div_iff₀ hc,mul_comm] at h₂
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) h₁)

theorem normalized_local {m : ℕ} (hm : 1 ≤ m) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ K : Set (Space (m+1)), Body K →
      K ⊆ cube (m+1) → contacts K → 0 < loss K → loss K < ε →
      c * loss K ^ (3/2:ℝ) * Real.log (1/loss K) ≤ deficit K := by
  obtain ⟨ε,k,hε,hk,hM⟩ := local_M hm
  obtain ⟨C,hC,h⟩ := fixed_expansion (Nat.succ_pos m)
  refine ⟨k, min ε (min (1/Real.exp 1) ((k/C)^4)),hk,by positivity,?_⟩
  intro K hK hq ha hp hp'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp'
  have hb := hM K hK hq ha hp h₁
  have he := (abs_le.mp ((h K hK hq).trans (absorb_power hC hk hp h₂))).1
  have hl : k * loss K ^ (3/2:ℝ) * Real.log (1/loss K) ≤ (1-loss K)^2 * deficit K :=
    by linarith
  have hd := loss_lt_one hK
  have hl' : 0 < Real.log (1/loss K) := Real.log_pos ((one_lt_div hp).mpr hd)
  have hpos : 0 < deficit K := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl)
    (sq_nonneg _)
  exact hl.trans (mul_le_of_le_one_left hpos.le (by nlinarith))

/-- Theorem 2.1. The fixed-dimensional lower bound and both sharp limits. -/
theorem local_comparison : LocalComparison := by
  intro n hn
  obtain _ | m := n
  · omega
  have hm : 1 ≤ m := by omega
  let i : Fin (m+1) := ⟨0,by omega⟩
  let j : Fin (m+1) := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  refine ⟨?_,cut_first_limit i j hij,cut_second_limit i j hij⟩
  obtain ⟨c,ε,hc,hε,h⟩ := normalized_local hm
  refine ⟨c,ε,hc,hε,?_⟩
  intro K hk hp hp'
  obtain ⟨T,hq,ha,_,he⟩ := polar_normalization hk
  rw [he] at hp hp' ⊢
  rw [← deficit_linear hk T]
  exact h _ (hk.frame T) hq ha hp hp'

end Midpoint
