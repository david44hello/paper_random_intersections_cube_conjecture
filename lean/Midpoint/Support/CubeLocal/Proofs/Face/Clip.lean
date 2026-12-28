-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Tests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

def denom (t : ℝ) := 1 + 250 * max (1 - t^2) 0
def strip (t : ℝ) := 2 * t^2 / denom t ^ 2

theorem denom_ge (t : ℝ) : 1 ≤ denom t := by unfold denom; exact le_add_of_nonneg_right (by positivity)
theorem denom_pos (t : ℝ) : 0 < denom t := zero_lt_one.trans_le (denom_ge t)
theorem strip_nn (t : ℝ) : 0 ≤ strip t := by unfold strip; positivity
@[fun_prop] theorem cont_strip : Continuous strip := by
  unfold strip
  exact Continuous.div (by fun_prop) (by unfold denom; fun_prop) (fun t => pow_ne_zero _ (denom_pos t).ne')

theorem a_bounds {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    W x i ≤ a x i ∧ a x i ≤ 1000 * W x i := by
  obtain ⟨_,hw,hu⟩ := bounds hx i
  exact ⟨le_min hu (by linarith), min_le_right _ _⟩

structure Clip (n : ℕ) where
  f : Space n → ℝ
  m : Space n
  ε : ℝ
  pos : 0 < ε
  smooth : Smooth f

namespace Clip
variable (k : Clip n)

def q (x : Space n) (i : Fin n) := a x i * v k.f k.m x i
def R (x : Space n) := Real.sqrt (k.ε^2 + ∑ i, k.q x i ^ 2)
def p (x : Space n) (i : Fin n) := k.q x i / k.R x
def A (x : Space n) (i : Fin n) := k.q x i ^ 2 / k.R x
def C (x : Space n) (i j : Fin n) := a x i * U k.f x i j
def proj (x : Space n) (j : Fin n) := ∑ i, k.p x i * k.C x i j
def tail (x : Space n) := ∑ j, strip (x j) * k.A x j
def Z (x : Space n) := 1000 * trH k.f x + 2 * k.tail x
def B (x : Space n) (i : Fin n) := 2000 * H k.f x i i + k.p x i ^ 2 * (1000 * trH k.f x)
def G (x : Space n) (i : Fin n) := 2 * |k.p x i| * len (k.C x i) + k.p x i ^ 2 * k.Z x

theorem R_pos (x : Space n) : 0 < k.R x := by
  have hp := k.pos
  unfold R; positivity
theorem A_nn (x : Space n) (i : Fin n) : 0 ≤ k.A x i :=
  div_nonneg (sq_nonneg _) (k.R_pos x).le

@[fun_prop] theorem cq (i : Fin n) : Continuous fun x => k.q x i :=
  (ca i).mul (k.smooth.cv_i k.m i)
@[fun_prop] theorem cR : Continuous k.R := by unfold R; fun_prop
@[fun_prop] theorem cp (i : Fin n) : Continuous fun x => k.p x i :=
  (k.cq i).div k.cR fun x => (k.R_pos x).ne'
@[fun_prop] theorem cA (i : Fin n) : Continuous fun x => k.A x i :=
  ((k.cq i).pow 2).div k.cR fun x => (k.R_pos x).ne'
@[fun_prop] theorem cC (i : Fin n) : Continuous fun x => k.C x i :=
  continuous_pi fun j => (ca i).mul (k.smooth.cU i j)
@[fun_prop] theorem ctail : Continuous k.tail := by unfold tail; fun_prop
@[fun_prop] theorem cZ : Continuous k.Z :=
  (continuous_const.mul k.smooth.ctr).add (continuous_const.mul k.ctail)
@[fun_prop] theorem cB (i : Fin n) : Continuous fun x => k.B x i :=
  (continuous_const.mul (k.smooth.cH i i)).add (((k.cp i).pow 2).mul
    (continuous_const.mul k.smooth.ctr))
@[fun_prop] theorem cG (i : Fin n) : Continuous fun x => k.G x i := by unfold G; fun_prop

theorem p_sq (x : Space n) : ∑ i, k.p x i ^ 2 ≤ 1 := by
  simp only [p, div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (pow_pos (k.R_pos x) 2), one_mul, R, Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem p_len (x : Space n) : len (k.p x) ≤ 1 := by
  rw [← sq_le_sq₀ (len_nn _) zero_le_one, len_sq, one_pow]; exact k.p_sq x

theorem p_le (x : Space n) (i : Fin n) : |k.p x i| ≤ 1 := (le_len _ i).trans (k.p_len x)

/-- The uniform error at every point is at most ε, even at q = 0. -/
theorem approx (x : Space n) : len (k.q x) ≤ (∑ i, k.A x i) + k.ε := by
  have hr := k.R_pos x
  have he := k.pos
  have hs : k.R x ^ 2 = k.ε^2 + ∑ i, k.q x i ^ 2 := Real.sq_sqrt (by positivity)
  have hl := len_sq (k.q x)
  have h1 : len (k.q x) ≤ k.R x := by nlinarith
  have h2 : k.ε ≤ k.R x := by nlinarith
  simp only [A, ← Finset.sum_div]
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr.le, mul_le_mul_of_nonneg_left h2 he.le]

theorem C_le {x : Space n} (hx : x ∈ cube n) (i j : Fin n) :
    |k.C x i j| ≤ 1000 * |H k.f x i j| := by
  obtain ⟨h1,h2⟩ := a_bounds hx i
  have hw := (bounds hx i).2.1
  rw [C, H_U, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (hw.trans h1), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

theorem C_sq {x : Space n} (hx : x ∈ cube n) :
    ∑ i, ∑ j, k.C x i j ^ 2 ≤ (1000 * trH k.f x)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k.smooth.frob x) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (k.C_le hx i j) 2

theorem proj_le {x : Space n} (hx : x ∈ cube n) :
    len (k.proj x) ≤ 1000 * trH k.f x := by
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (by norm_num) (k.smooth.tr_nn _)), len_sq]
  refine le_trans ?_ (k.C_sq hx)
  rw [Finset.sum_comm (f := fun i j => k.C x i j ^ 2)]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (cs (k.p x) (fun i => k.C x i j)).trans
    (mul_le_of_le_one_left (len_nn _) (k.p_len x))
  rw [← len_sq (fun i => k.C x i j), ← sq_abs (k.proj x j)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem sum_B {x : Space n} (_hx : x ∈ cube n) :
    ∑ i, k.B x i ≤ 3000 * trH k.f x := by
  simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have ht := k.smooth.tr_nn x
  have hp := mul_le_mul_of_nonneg_right (k.p_sq x) (show 0 ≤ 1000 * trH k.f x by positivity)
  unfold trH at *
  linarith

theorem sum_G {x : Space n} (hx : x ∈ cube n) :
    ∑ i, k.G x i ≤ 3000 * trH k.f x + 2 * k.tail x := by
  have ht := k.smooth.tr_nn x
  have hz : 0 ≤ k.Z x := add_nonneg (by positivity) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => mul_nonneg (strip_nn _) (k.A_nn _ j)))
  have hl : len (fun i => len (k.C x i)) ≤ 1000 * trH k.f x := by
    rw [← sq_le_sq₀ (len_nn _) (by positivity), len_sq]
    simp_rw [len_sq]
    exact k.C_sq hx
  have hp : len (fun i => |k.p x i|) ≤ 1 := by simpa [len,sqNorm] using k.p_len x
  have hh := (le_abs_self _).trans ((cs (fun i => |k.p x i|) (fun i => len (k.C x i))).trans
    ((mul_le_of_le_one_left (len_nn _) hp).trans hl))
  have hm := mul_le_mul_of_nonneg_right (k.p_sq x) hz
  simp only [G, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold Z at *
  linarith
end Clip

end Face
end CubeLocal
