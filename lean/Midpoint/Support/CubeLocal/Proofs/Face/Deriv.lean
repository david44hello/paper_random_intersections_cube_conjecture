-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Clip

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

def drift (x : Space n) (i : Fin n) := if W x i < γ then -2*x i else 0

theorem drift_le {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    |drift x i| ≤ 2 * strip (x i) := by
  obtain ⟨ht,hw,_⟩ := bounds hx i
  unfold drift
  split
  next ha =>
    have hs : 1 ≤ strip (x i) := by
      rw [strip, le_div_iff₀ (pow_pos (denom_pos _) 2), denom, max_eq_left (show 0 ≤ 1 - x i ^ 2 from hw)]
      unfold W at hw ha
      unfold γ at ha
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1.25 - (1 + 250 * (1 - x i ^ 2))) (by linarith : 0 ≤ 1.25 + (1 + 250 * (1 - x i ^ 2)))]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  next => rw [abs_zero]; exact mul_nonneg (by norm_num) (strip_nn _)

theorem da (x : Space n) (i j : Fin n) (hj : W x j ≠ γ) :
    Part (fun z => a z i) x j (if i = j then drift x j * a x j else 0) := by
  unfold Part
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl]
    have hl (t : ℝ) : line x j t j = x j + t * W x j := by
      simp [line, ray, e]
    have hd : HasDerivAt (fun t => W (line x j t) j) (-2 * x j * W x j) 0 := by
      simp only [W, hl]
      convert! ((((hasDerivAt_id' (0 : ℝ)).mul_const (W x j)).const_add (x j)).pow 2).const_sub 1 using 1
      simp [W]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hm : 1000 * W x j ≤ 1 := by unfold γ at hlt; linarith
      rw [drift, ite_eq_left hlt, a, min_eq_right hm, show -2 * x j * (1000 * W x j) =
        1000 * (-2 * x j * W x j) by ring]
      apply (hd.const_mul 1000).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (show W (line x j 0) j < γ by
        rwa [line_zero]))] with t ht
      exact min_eq_right (by change W (line x j t) j < γ at ht; unfold γ at ht; linarith)
    · rw [drift, ite_eq_right hgt.not_gt, zero_mul]
      apply (hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq
      filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (show γ < W (line x j 0) j by
        rwa [line_zero]))] with t ht
      exact min_eq_left (by change γ < W (line x j t) j at ht; unfold γ at ht; linarith)
  · rw [ite_eq_right hij]
    convert! hasDerivAt_const (0:ℝ) (a x i) using 1
    ext; simp [a,W,line,ray,e,hij]

namespace Clip
variable (k : Clip n)

def dR (x : Space n) (j : Fin n) := k.proj x j + drift x j * k.A x j
def dA (x : Space n) (i : Fin n) :=
  2 * k.p x i * k.C x i i - k.p x i ^ 2 * k.proj x i +
    drift x i * k.A x i * (2 - k.p x i ^ 2)

theorem dq (x : Space n) (i j : Fin n) (hj : W x j ≠ γ) :
    Part (fun z => k.q z i) x j
      (k.C x i j + if i = j then drift x j * k.q x j else 0) := by
  have hv := k.smooth.dv k.m x i j
  have ha := da x i j hj
  unfold Part at *
  convert! ha.mul hv using 1
  simp only [line_zero, q, C]
  split
  · subst i; ring
  · ring

theorem R_deriv (x : Space n) (j : Fin n) (hj : W x j ≠ γ) : Part k.R x j (k.dR x j) := by
  have hp := k.pos
  have hd (i : Fin n) : HasDerivAt (fun t => k.q (line x j t) i ^ 2)
      (2*k.q x i * (k.C x i j + if i = j then drift x j * k.q x j else 0)) 0 := by
    have hu := k.dq x i j hj
    unfold Part at hu
    simpa only [Nat.cast_ofNat, line_zero, Pi.pow_apply, Nat.reduceSub, pow_one] using! hu.pow 2
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have hd' := (hs.const_add (k.ε^2)).sqrt (by dsimp; positivity)
  unfold Part
  convert! hd' using 1
  simp only [line_zero]
  change _ = _ / (2 * k.R x)
  rw [eq_div_iff (by have := k.R_pos x; positivity)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold dR proj p A
  rw [add_mul, Finset.sum_mul]
  have hr := k.R_pos x
  congr 1
  · apply Finset.sum_congr rfl; intro i _; field_simp
  · field_simp

theorem dR_le {x : Space n} (hx : x ∈ cube n) : len (k.dR x) ≤ k.Z x := by
  refine (len_add (k.proj x) (fun j => drift x j * k.A x j)).trans
    (add_le_add (k.proj_le hx) ((len_sum _).trans ?_))
  rw [tail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (k.A_nn _ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (drift_le hx j) (k.A_nn _ _)

theorem A_deriv (x : Space n) (i : Fin n) (hi : W x i ≠ γ) :
    Part (fun z => k.A z i) x i (k.dA x i) := by
  have hr := k.R_pos x
  have hu := k.dq x i i hi
  have hd := k.R_deriv x i hi
  unfold Part at *
  convert! (hu.pow 2).div hd (by simpa only [line_zero] using hr.ne') using 1
  simp only [line_zero, Pi.pow_apply, Nat.cast_ofNat, eq_self, ite_true, dA, dR, p, A]
  field_simp
  ring

theorem B_nn (x : Space n) (i : Fin n) : 0 ≤ k.B x i :=
  add_nonneg (mul_nonneg (by norm_num) (k.smooth.diag_nn x i))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (k.smooth.tr_nn _)))

theorem outward {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    x i * k.dA x i ≤ k.B x i := by
  have hp := k.p_le x i
  have hc := k.C_le hx i i
  rw [abs_of_nonneg (k.smooth.diag_nn _ _)] at hc
  have hj := (le_len (k.proj x) i).trans (k.proj_le hx)
  have hl : |2 * k.p x i * k.C x i i - k.p x i ^ 2 * k.proj x i| ≤ k.B x i := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (k.C x i i))]
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)
  have hs : x i * drift x i ≤ 0 := by unfold drift; split <;> nlinarith [sq_nonneg (x i)]
  have hq : 0 ≤ 2 - k.p x i ^ 2 := by nlinarith [sq_abs (k.p x i), abs_nonneg (k.p x i)]
  have hd := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs (k.A_nn x i)) hq
  rw [dA, mul_add, ← mul_assoc, ← mul_assoc]
  refine (add_le_of_nonpos_right hd).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bounds hx i).1).trans hl
end Clip

end Face
end CubeLocal
