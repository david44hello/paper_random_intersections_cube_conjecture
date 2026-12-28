-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.RayProfile

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.RadialGap (theta profile rad ray_mem ray_mem_cube rad_pos)
open scoped Topology
namespace Midpoint
variable {m n : ℕ}

def totalWeight (x : Space n) := ∑ i, W (x i)

@[fun_prop] theorem totalWeight_cont : Continuous (totalWeight (n := n)) :=
  continuous_finsetSum _ fun i _ => weight_continuous.comp (continuous_apply i)

theorem W_abs (x : ℝ) : W |x| = W x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,weight_even]

theorem W_bound {x : ℝ} (hx : |x| ≤ 1) : W x ≤ 12 := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have h₁ := log_mul_upper (by linarith : 0 ≤ 1-x) (by linarith : 1-x ≤ 2)
  have h₂ := log_mul_upper (by linarith : 0 ≤ 1+x) (by linarith : 1+x ≤ 2)
  rw [W]
  nlinarith [pow_le_pow_left₀ (abs_nonneg x) hx 2,sq_abs x]

theorem totalWeight_bound {x : Space n} (hx : x ∈ cube n) : totalWeight x ≤ 12*n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => W_bound (cube_mem.mp hx i))
  simpa [totalWeight,mul_comm] using h

theorem W_tangent {x r : ℝ} (hx : |x| ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    W x - W (r*x) ≤ 18*(1-r) := by
  have h := W_slope (mul_nonneg hr (abs_nonneg x))
    (mul_le_of_le_one_left (abs_nonneg x) hr') hx
  rw [← abs_of_nonneg hr,← abs_mul,W_abs,W_abs] at h
  rw [abs_mul,abs_of_nonneg hr] at h
  nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr hr') hx]

def tangentCost (m : ℕ) : ℝ := 18*m + 12*(m+1:ℝ)*m

theorem ray_weight_bound (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    W r + totalWeight z - tangentCost m*(1-r) ≤ r^m * totalWeight (r • theta i z) := by
  have hs : totalWeight (r • theta i z) = W r + ∑ j, W (r*z j) := by
    unfold totalWeight
    rw [Fin.sum_univ_succAbove _ i]
    simp [RadialGap.theta]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun j _ => W_tangent (cube_mem.mp hz j) hr hr'
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have ht := totalWeight_bound ((ray_mem_cube i hz hr).mpr hr')
  push_cast at ht
  have h := (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (pow_le_one₀ hr hr' (n := m)))).trans
    (mul_le_mul_of_nonneg_right (pow_width hr m) (by positivity))
  unfold tangentCost
  unfold totalWeight at *
  linarith

theorem normal_gain {r f : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : f ≤ 1/2) (hw : 1-r ≤ f) (he : 1-r = r*f) :
    3/80 * Q f ≤ ∫ u in r..1, W u := by
  have h₀ := sub_nonneg.mpr hr'
  have h₁ := h₀.trans hw
  have hr₂ : 1/2 ≤ r := by linarith
  have hh := Q_compare h₀ hw (by linarith : f ≤ 1) (by nlinarith)
  have hq := Q_nonneg h₀ (by linarith)
  have hp := primitive_bound hr hr'
  have hu : (∫ x in (0:ℝ)..1, W x) = 0 := by
    have h := primitive_eval zero_le_one le_rfl
    norm_num [U] at h
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (weight_continuous.intervalIntegrable 0 r) (weight_continuous.intervalIntegrable r 1)] at hu
  have ht : 3/10*r*Q (1-r) ≤ -(∫ x in (0:ℝ)..r, W x) := by rw [Q_eq]; linarith
  nlinarith

theorem Q_absorbs (C : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ x ∈ Icc (0:ℝ) δ, C*x^2 ≤ 1/80 * Q x := by
  let d := Real.exp (1-80*C)
  refine ⟨min d (1/2),lt_min (Real.exp_pos _) (by norm_num),min_le_right _ _,?_⟩
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · simp [← h]
  have hl := Real.log_le_log h (hx.2.trans (min_le_left _ _))
  unfold d at hl
  rw [Real.log_exp] at hl
  rw [Q_eq,L,ite_eq_right h.ne',Real.log_div (Real.exp_pos _).ne' h.ne',Real.log_exp]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg x)]

theorem ray_gain (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) {r f : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hf : f ≤ 1/2) (hw : 1-r ≤ f) (he : 1-r = r*f)
    (hc : (tangentCost m + 12*m)*f^2 ≤ 1/80 * Q f) :
    1/40 * Q f + f * totalWeight z ≤ ∫ t in r..1, t^m * totalWeight (t • theta i z) := by
  have hp : 0 ≤ f := (sub_nonneg.mpr hr').trans hw
  have hcost : 0 ≤ tangentCost m := by unfold tangentCost; positivity
  have h₁ : (∫ t in r..1, W t + (totalWeight z - tangentCost m*f)) ≤
      ∫ t in r..1, t^m * totalWeight (t • theta i z) := by
    refine intervalIntegral.integral_mono_on hr'
      ((weight_continuous.add continuous_const).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    refine le_trans ?_ (ray_weight_bound i hz (hr.trans ht.1) ht.2)
    linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1-t ≤ f) hcost]
  rw [intervalIntegral.integral_add (weight_continuous.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul] at h₁
  have h₂ : (f-(1-r))*totalWeight z ≤ f^2*(12*m) := by
    have h₃ : f-(1-r) ≤ f^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (totalWeight_bound hz) (sub_nonneg.mpr hw)).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hp) hcost
  linarith [normal_gain hr hr' hf hw he]

end Midpoint
