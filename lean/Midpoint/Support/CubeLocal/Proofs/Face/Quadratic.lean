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

variable {f : Space n → ℝ} {δ : ℝ}

theorem Smooth.median_cost (h : Smooth f) (ho : Osc f δ) (m : Space n)
    (hm : ∀ i, Center (fun x => W x i ^ 2) (fun x => v f m x i)) :
    ∑ i, |m i| ≤ 15 / 2 * δ := by
  have hc := h.cgrad
  have aux (i : Fin n) :
      |m i| ≤ 15 / 4 * ∫ x, W x i ^ 2 * |grad f x i| ∂μ n := by
    have hh := hm i (-m i)
    simp only [v, sub_neg_eq_add, sub_add_cancel] at hh
    have hl := mono (F := fun x => W x i ^ 2 * |m i|)
      (G := fun x => W x i ^ 2 * |grad f x i| + W x i ^ 2 * |grad f x i - m i|)
      (by fun_prop) (by fun_prop) (by
        intro x _
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa [abs_sub_comm (m i) (grad f x i)] using abs_sub_le (grad f x i) 0 (grad f x i - m i))
    rw [integral_mul_const, W_mean, integral_add (int (by fun_prop)) (int (by fun_prop))] at hl
    linarith
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => aux i)).trans ?_
  rw [← Finset.mul_sum, sum_int (fun i x => W x i ^ 2 * |grad f x i|) (by intro; fun_prop)]
  have hi := mono (F := fun x => ∑ i, W x i ^ 2 * |grad f x i|) (G := fun _ => 2 * δ)
    (by fun_prop) continuous_const (by
      intro x hx
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h.slopes ho hx)
      obtain ⟨_,hh,hu⟩ := bounds hx i
      exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))
  simp only [integral_const, probReal_univ, one_smul] at hi
  linarith

theorem Smooth.min_sq (h : Smooth f) (m : Space n) (i : Fin n) :
    (∫ x, residual f x i ^ 2 ∂μ n) ≤ ∫ x, (W x i * v f m x i)^2 ∂μ n := by
  have hc := h.cgrad i
  let b := β f i
  have hr := mono (F := fun x => (W x i * (grad f x i - b)) ^ 2)
    (G := fun x => (W x i * (grad f x i - m i)) ^ 2 +
      (2*(m i-b) * (W x i ^ 2 * grad f x i) - 2*(m i-b)*b * W x i ^ 2))
    (by fun_prop) (by fun_prop) (by
      intro x _
      nlinarith only [sq_nonneg (W x i * (m i - b))])
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_const_mul,
    integral_const_mul, W_mean] at hr
  have he : (∫ x, W x i ^ 2 * grad f x i ∂μ n) = (8/15) * b := by
    unfold b β; ring
  rw [he, show 2*(m i-b)*(8/15*b) - 2*(m i-b)*b*(8/15) = 0 by ring, add_zero] at hr
  exact hr

theorem Smooth.quad_coord (h : Smooth f) (hC : CheegerSquare n) (m : Space n) (i : Fin n)
    (hm : Center (fun x => W x i ^ 2) (fun x => v f m x i)) :
    (∫ x, residual f x i ^ 2 ∂μ n) ≤
      10 * ∫ x, |W x i * v f m x i| * trH f x ∂μ n := by
  have hc := h.cv_i m i
  have ht := h.ctr
  have he := hm.mul (by fun_prop) (fun _ _ => sq_nonneg _) hc hc.abs (fun _ _ => abs_nonneg _)
  have htst := hC i (fun x => signedSq (v f m x i))
    (fun x => 2 * (|W x i * v f m x i| * trH f x))
    (hc.abs.mul hc) (by fun_prop) he (by
      intro x hx
      refine ⟨_, h.dsigned m x i, ?_⟩
      have hw := (bounds hx.1 i).2.1
      have hr := h.row x i
      rw [H_U, len_mul, abs_of_nonneg hw] at hr
      rw [len_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |v f m x i|),
        abs_mul, abs_of_nonneg hw]
      nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hw (abs_nonneg (v f m x i)))])
  rw [integral_const_mul] at htst
  simp only [signedSq, abs_mul, abs_abs, ← sq, sq_abs] at htst
  refine (h.min_sq m i).trans ?_
  simp_rw [mul_pow, abs_mul]
  linarith

theorem Smooth.quadratic (h : Smooth f) (ho : Osc f δ) (hC : CheegerSquare n) :
    (∫ x, sqNorm (residual f x) ∂μ n) ≤ 380 * δ * L f := by
  choose m hm using fun i : Fin n => center_exists (w := fun x => W x i ^ 2)
    (by fun_prop) (fun _ _ => sq_nonneg _) (h.cgrad i)
  have hcost := h.median_cost ho m hm
  have hv := h.cv_i m
  have ht := h.ctr
  have hc := h.cgrad
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => h.quad_coord hC m i (hm i)
  rw [sum_int (fun i x => residual f x i ^ 2) (by intro; unfold residual weighted; simp only [Pi.sub_apply]; fun_prop),
    ← Finset.mul_sum, sum_int (fun i x => |W x i * v f m x i| * trH f x) (by intro; fun_prop)] at hi
  refine hi.trans ?_
  have hh := mono (F := fun x => ∑ i, |W x i * v f m x i| * trH f x)
    (G := fun x => (19/2 * δ) * trH f x) (by fun_prop) (by fun_prop) (by
      intro x hx
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (h.tr_nn _)
      calc
        _ ≤ ∑ i, (W x i * |grad f x i| + |m i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨_, hw, hu⟩ := bounds hx i
          rw [abs_mul, abs_of_nonneg hw, v]
          nlinarith only [mul_le_mul_of_nonneg_left (abs_sub (grad f x i) (m i)) hw,
            mul_le_mul_of_nonneg_right hu (abs_nonneg (m i))]
        _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [h.slopes ho hx])
  rw [integral_const_mul, h.trace] at hh
  linarith

end Face
end CubeLocal
