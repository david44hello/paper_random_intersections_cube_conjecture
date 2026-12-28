-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Covariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

variable {n : ℕ} {K : Set (Space n)}

/-- The two signed deficits, with the reference moment written as n times
the cube volume divided by three. -/
def a (K : Set (Space n)) : ℝ := 1 - vol K / vol (cube n)
def c (K : Set (Space n)) : ℝ := 1 - 3 * (∫ x in K, sqNorm x) / (n * vol (cube n))

theorem volume_ratio_pos (hK : Body K) : 0 < 1 - a K := by
  rw [a, sub_sub_cancel]
  exact div_pos hK.vol_pos (cube_body n).vol_pos

theorem moment_ratio (hK : Body K) :
    1 - c K = 3 * (1 - a K) * ((cov (unif K)).trace / n) := by
  rw [a, c, sub_sub_cancel, sub_sub_cancel, cov_trace hK]
  have hv := hK.vol_pos
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

theorem moment_ratio_pos (hK : Body K) (hn : 0 < n) : 0 < 1 - c K := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [moment_ratio hK]
  exact mul_pos (mul_pos (by norm_num) (volume_ratio_pos hK))
    (div_pos (cov_posDef hK).trace_pos (by positivity))

theorem gap_log_bound (hK : Body K) (hn : 0 < n) :
    n * Real.log ((1 - a K) ^ (1 + 2 / (n:ℝ)) / (1 - c K)) ≤ gap (unif K) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hp := volume_ratio_pos hK
  have hq := moment_ratio_pos hK hn
  have ht : 0 < (cov (unif K)).trace / n :=
    div_pos (cov_posDef hK).trace_pos (by positivity)
  rw [Real.log_div (Real.rpow_pos_of_pos hp _).ne' hq.ne', Real.log_rpow hp,
    moment_ratio hK, Real.log_mul (by positivity) ht.ne', Real.log_mul (by norm_num) hp.ne',
    a, sub_sub_cancel, Real.log_div hK.vol_pos.ne' (cube_body n).vol_pos.ne', cube_vol,
    Real.log_pow, gap, hK.entropy]
  have h12 : Real.log 12 = Real.log 3 + 2 * Real.log 2 := by
    rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  rw [h12]
  refine le_trans (le_of_eq ?_) (sub_le_sub_left (logdet_le_trace (cov_posDef hK) hn) _)
  field_simp
  ring

/-- This implication uses no sign assumption on a or c. -/
theorem signed_log_lower {s u L : ℝ} (hn : 2 ≤ n)
    (hs : 0 < s) (hu : 0 < u) (hs' : s ≤ 2) (hL : 0 ≤ L)
    (hsign : L / 2 ≤ (1-u) - (1 + 2 / (n:ℝ)) * (1-s)) :
    n * L / 8 ≤ n * Real.log (s ^ (1 + 2 / (n:ℝ)) / u) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let p := 1 + 2 / (n : ℝ)
  have hp : 1 ≤ p := by unfold p; simp; positivity
  have hp' : p ≤ 2 := by
    have : 2 / (n : ℝ) ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
    unfold p
    linarith
  have hb := one_add_mul_self_le_rpow_one_add (show -1 ≤ s-1 by linarith) hp
  rw [add_sub_cancel] at hb
  have hdiff : L / 2 ≤ s ^ p - u := by
    change L / 2 ≤ (1-u) - p * (1-s) at hsign
    linarith
  have hupp : s ^ p ≤ 4 := calc
    _ ≤ (2:ℝ) ^ p := Real.rpow_le_rpow hs.le hs' (by linarith)
    _ ≤ (2:ℝ) ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'
    _ = 4 := by norm_num
  have hbpos := Real.rpow_pos_of_pos hs p
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hbpos)
  rw [← inv_div, Real.log_inv, inv_div] at hlog
  have he : u / s ^ p ≤ 1 - L / 8 :=
    (div_le_iff₀ hbpos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hupp hL])
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hn0.le
  change L / 8 ≤ Real.log (s ^ p / u)
  linarith

theorem signed_to_gap (hK : Body K) (hn : 2 ≤ n) {L : ℝ} (hL : 0 ≤ L)
    (hv : 1 - a K ≤ 2)
    (hsign : L / 2 ≤ c K - (1 + 2 / (n:ℝ)) * a K) :
    n * L / 8 ≤ gap (unif K) := by
  have hn0 : 0 < n := by omega
  apply le_trans _ (gap_log_bound hK hn0)
  apply signed_log_lower hn (volume_ratio_pos hK) (moment_ratio_pos hK hn0) hv hL
  simpa only [sub_sub_cancel] using hsign

end RadialGap
end CubeLocal
