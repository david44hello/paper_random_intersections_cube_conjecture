-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Deriv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

namespace Clip
variable (k : Clip n)
def test (x : Space n) (i : Fin n) := signedSq (v k.f k.m x i) / k.R x
def derivTest (x : Space n) (i j : Fin n) :=
  (2 * |v k.f k.m x i| / k.R x) * U k.f x i j -
    (signedSq (v k.f k.m x i) / k.R x ^ 2) * k.dR x j

@[fun_prop] theorem ctest (i : Fin n) : Continuous (fun x => k.test x i) :=
  ((k.smooth.cv_i k.m i).abs.mul (k.smooth.cv_i k.m i)).div k.cR fun x => (k.R_pos x).ne'

theorem test_deriv (x : Space n) (i j : Fin n) (hj : W x j ≠ γ) :
    Part (fun z => k.test z i) x j (k.derivTest x i j) := by
  have hv := k.smooth.dsigned k.m x i j
  have hr := k.R_deriv x j hj
  unfold Part at *
  convert! hv.div hr (by simpa only [line_zero] using (k.R_pos x).ne') using 1
  simp only [line_zero, derivTest]
  have := k.R_pos x
  field_simp

theorem test_bound {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    a x i ^ 2 * len (k.derivTest x i) ≤ k.G x i := by
  let w := v k.f k.m x i
  have hr := k.R_pos x
  have ha := (bounds hx i).2.1.trans (a_bounds hx i).1
  have hh := len_sub (fun j => 2 * |w| / k.R x * U k.f x i j)
    (fun j => signedSq w / k.R x ^ 2 * k.dR x j)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (a x i))).trans ?_
  rw [len_mul, len_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |w| / k.R x),
    abs_div, signedSq, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (k.R x)), mul_add]
  unfold G
  apply add_le_add
  · change _ ≤ 2 * |a x i * w / k.R x| * len (fun j => a x i * U k.f x i j)
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hr, len_mul, abs_of_nonneg ha]
    exact le_of_eq (by ring)
  · rw [← mul_assoc, ← sq, sq_abs, show a x i ^ 2 * (w ^ 2 / k.R x ^ 2) = k.p x i ^ 2 by
      simp [p,q,w,div_pow,mul_pow,mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left (k.dR_le hx) (sq_nonneg _)

theorem test_center (i : Fin n)
    (hm : Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    Center (fun x => a x i ^ 2) (fun x => k.test x i) := by
  have hv := k.smooth.cv_i k.m i
  have hc := hm.mul (by fun_prop) (fun _ _ => sq_nonneg _) hv
    (hv.abs.div k.cR fun x => (k.R_pos x).ne')
    (fun x _ => div_nonneg (abs_nonneg _) (k.R_pos x).le)
  simpa only [test, signedSq, Pi.div_apply, div_mul_eq_mul_div] using hc

theorem clip_coord (hC : CheegerClip n) (i : Fin n)
    (hm : Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (∫ x, k.A x i ∂μ n) ≤ 10 * ∫ x, k.G x i ∂μ n := by
  have he (x : Space n) : a x i ^ 2 * |k.test x i| = k.A x i := by
    rw [test, abs_div, abs_of_pos (k.R_pos x), signedSq, abs_mul, abs_abs, ← sq, sq_abs,
      A, q, mul_pow, mul_div_assoc]
  have hh := hC i _ _ (k.ctest i) (k.cG i) (k.test_center i hm)
    (fun x hx => ⟨k.derivTest x i, fun j => k.test_deriv x i j (hx.2 j).2, k.test_bound hx.1 i⟩)
  simpa only [he] using hh

theorem faceerror (hC : CheegerClip n)
    (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (∫ x, ∑ i, k.A x i ∂μ n) ≤ 30000 * (∫ x, trH k.f x ∂μ n) + 20 * ∫ x, k.tail x ∂μ n := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => k.clip_coord hC i (hm i)
  rw [sum_int (fun i x => k.A x i) k.cA, ← Finset.mul_sum, sum_int (fun i x => k.G x i) k.cG] at hh
  have ht := k.smooth.ctr
  have hg := mono (by fun_prop) (by fun_prop) (fun _ hx => k.sum_G hx)
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_const_mul, integral_const_mul] at hg
  linarith
end Clip

end Face
end CubeLocal
