-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Cones

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

variable {m n : ℕ} {K : Set (Space (m+1))}

def profile (K : Set (Space (m+1))) (i : Fin (m+1)) (z : Space m) :=
  gauge K (i.insertNth (1:ℝ) z) - 1

def rad (K : Set (Space (m+1))) (i : Fin (m+1)) (z : Space m) :=
  (gauge K (theta i z))⁻¹

theorem theta_ne (i : Fin (m+1)) (z : Space m) : theta i z ≠ 0 := by
  intro hh
  simpa [theta] using congrFun hh i

theorem gauge_theta_pos (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (z : Space m) : 0 < gauge K (theta i z) :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0))
    (hK.compact.isVonNBounded ℝ)).mpr (theta_ne i z)

theorem rad_pos (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (z : Space m) : 0 < rad K i z :=
  inv_pos.mpr (gauge_theta_pos hK h0 i z)

theorem rad_pow (K : Set (Space (m+1))) (i : Fin (m+1)) (z : Space m) (j : ℕ) :
    rad K i z ^ j = P j (profile K i z) := by
  simp [rad, profile, theta, P, inv_pow]

theorem ray_mem (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (z : Space m) {r : ℝ} (hr : 0 ≤ r) :
    r • theta i z ∈ K ↔ r ≤ rad K i z := by
  have hc := gauge_le_one_iff_mem_closure (x := r • theta i z) hK.convex
    (mem_interior_iff_mem_nhds.mp h0)
  rw [hK.compact.isClosed.closure_eq, gauge_smul_of_nonneg hr, smul_eq_mul] at hc
  rw [← hc, rad, ← one_div, le_div_iff₀ (gauge_theta_pos hK h0 i z)]

theorem ray_mem_cube (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m)
    {r : ℝ} (hr : 0 ≤ r) : r • theta i z ∈ cube (m+1) ↔ r ≤ 1 := by
  constructor
  · intro hx
    simpa [theta] using hx.2 i
  · intro hr1
    have ht : theta i z ∈ cube (m+1) :=
      insert_mem_cube i hz (right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    have hle (j : Fin (m+1)) : |(r • theta i z) j| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
      exact (mul_le_of_le_one_right hr (abs_le.mpr ⟨ht.1 j, ht.2 j⟩)).trans hr1
    exact ⟨fun j => (abs_le.mp (hle j)).1, fun j => (abs_le.mp (hle j)).2⟩

theorem sqNorm_smul (r : ℝ) (x : Space n) : sqNorm (r • x) = r^2 * sqNorm x := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

theorem sqNorm_theta (i : Fin (m+1)) (z : Space m) :
    3 * sqNorm (theta i z) = ((m+1:ℕ):ℝ) + 2 + D z := by
  unfold D sqNorm
  rw [Fin.sum_univ_succAbove _ i]
  simp [theta]
  ring

private theorem pow_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    (∫ r in Ioi (0:ℝ), (Ioc a b).indicator (fun r => r^j) r) =
      (b^(j+1)-a^(j+1)) / ((j+1:ℕ):ℝ) := by
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc a b ⊆ Ioi 0 from fun _ hr => lt_of_le_of_lt ha hr.1),
    ← intervalIntegral.integral_of_le hab, integral_pow]
  push_cast
  rfl

theorem ray_volume (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (z : Space m) :
    (∫ r in Ioi (0:ℝ), r^m * K.indicator (fun _ => (1:ℝ)) (r • theta i z)) =
      P (m+1) (profile K i z) / ((m+1:ℕ):ℝ) := by
  have hp := rad_pos hK h0 i z
  refine Eq.trans ?_ ((pow_interval le_rfl hp.le m).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have he := ray_mem hK h0 i z (le_of_lt hr)
    simp [indicator, he, show 0 < r from hr]
  · rw [zero_pow (Nat.succ_ne_zero m), sub_zero, rad_pow]

theorem ray_moment (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (z : Space m) :
    (∫ r in Ioi (0:ℝ), r^m * K.indicator sqNorm (r • theta i z)) =
      sqNorm (theta i z) * (P (m+1+2) (profile K i z) / ((m+1+2:ℕ):ℝ)) := by
  have hp := rad_pos hK h0 i z
  have he := pow_interval le_rfl hp.le (m+2)
  rw [zero_pow (by omega : m+2+1 ≠ 0), sub_zero, rad_pow] at he
  rw [← he, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hx := ray_mem hK h0 i z (le_of_lt hr)
  by_cases hu : r ≤ rad K i z
  · simp [hx.mpr hu, show 0 < r from hr, hu, sqNorm_smul, pow_add]
    ring
  · simp [mt hx.mp hu, hu]

theorem ray_deviation (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    (∫ r in Ioi (0:ℝ), r^m * (K ∆ cube (m+1)).indicator (fun _ => (1:ℝ)) (r • theta i z)) =
      |P (m+1) (profile K i z) - 1| / ((m+1:ℕ):ℝ) := by
  have hp := rad_pos hK h0 i z
  have hx (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      r • theta i z ∈ K ∆ cube (m+1) ↔
        r ∈ Ioc (min (rad K i z) 1) (max (rad K i z) 1) := by
    rw [mem_symmDiff, ray_mem hK h0 i z (le_of_lt hr), ray_mem_cube i hz (le_of_lt hr),
      mem_Ioc]
    grind
  refine Eq.trans ?_ ((pow_interval (le_min hp.le zero_le_one) (show min (rad K i z) 1 ≤ max (rad K i z) 1 from min_le_max) m).trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [indicator, hx r hr]
  · rw [← rad_pow]
    rcases le_total (rad K i z) 1 with hl|hl
    · have hv := pow_le_one₀ hp.le hl (n := m+1)
      rw [max_eq_right hl, min_eq_left hl, one_pow, abs_of_nonpos (sub_nonpos.mpr hv), neg_sub]
    · have hv := one_le_pow₀ hl (n := m+1)
      rw [max_eq_left hl, min_eq_right hl, one_pow, abs_of_nonneg (sub_nonneg.mpr hv)]

end RadialGap
end CubeLocal
