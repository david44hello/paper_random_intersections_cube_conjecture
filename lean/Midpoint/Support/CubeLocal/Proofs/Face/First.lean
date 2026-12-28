-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Absorb

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

theorem len_int (F : Space n → Space n) (h : ∀ i, Continuous fun x => F x i) :
    len (fun i => ∫ x, F x i ∂μ n) ≤ ∫ x, len (F x) ∂μ n := by
  let u : Space n := fun i => ∫ x, F x i ∂μ n
  have hc : Continuous F := continuous_pi h
  by_cases hu : len u = 0
  · exact hu.le.trans (integral_nonneg fun _ => len_nn _)
  have hm := mono (F := fun x => ∑ i, u i * F x i) (G := fun x => len u * len (F x))
    (by fun_prop) (by fun_prop) (fun x _ => (le_abs_self _).trans (cs u (F x)))
  rw [← sum_int (fun i x => u i * F x i) (by intro; fun_prop), integral_const_mul] at hm
  simp_rw [integral_const_mul] at hm
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (len_nn u) (Ne.symm hu))
  change len u * len u ≤ _
  rw [← sq, len_sq]
  simpa only [sq] using hm

variable {f : Space n → ℝ}

theorem Smooth.beta_sub (h : Smooth f) (m : Space n) (i : Fin n) :
    β f i - m i = 15 / 8 * ∫ x, W x i ^ 2 * v f m x i ∂μ n := by
  have hc := h.cgrad i
  simp only [v, mul_sub]
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_mul_const, W_mean, β]
  ring

theorem Smooth.first_grad (h : Smooth f) (hC : CheegerClip n) :
    (∫ x, len (residual f x) ∂μ n) ≤ 1125000 * L f := by
  choose m hm using fun i : Fin n => center_exists (w := fun x => a x i ^ 2)
    (by fun_prop) (fun _ _ => sq_nonneg _) (h.cgrad i)
  let Q := fun x i => a x i * v f m x i
  let V := fun x i => W x i ^ 2 * v f m x i
  have hv := h.cv_i m
  have hq : Continuous Q := continuous_pi fun i => (ca i).mul (hv i)
  have hV : Continuous V := continuous_pi fun i => ((cont_W i).pow 2).mul (hv i)
  have h0 : (∫ x, len (Q x) ∂μ n) ≤ (9000000/23) * L f := h.clipped hC m hm
  have hw (x : Space n) (hx : x ∈ cube n) (i : Fin n) :
      W x i ≤ a x i ∧ 0 ≤ a x i :=
    ⟨(a_bounds hx i).1, (bounds hx i).2.1.trans (a_bounds hx i).1⟩
  have h1 : len (β f - m) ≤ 15/8 * (∫ x, len (Q x) ∂μ n) := by
    have he : β f - m = fun i => 15/8 * (∫ x, V x i ∂μ n) := funext (h.beta_sub m)
    rw [he, len_mul, abs_of_pos (by norm_num : (0:ℝ)<15/8)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (len_int V (by intro; unfold V; fun_prop)).trans
      (mono (by fun_prop) (by fun_prop) ?_)
    intro x hx
    apply len_mono
    intro i
    obtain ⟨_,hl,hr⟩ := bounds hx i
    unfold V Q
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hw x hx i).2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hw x hx i).1]) (abs_nonneg _)
  have hc := h.cgrad
  have h2 := mono (F := fun x => len (residual f x))
    (G := fun x => len (Q x) + len (β f - m))
    (by unfold residual weighted; simp only [Pi.sub_apply]; fun_prop) (by fun_prop) (by
      intro x hx
      have he : residual f x = fun i => W x i * v f m x i - W x i * (β f - m) i := by
        ext i; simp [residual, weighted, v]; ring
      rw [he]
      refine (len_sub _ _).trans (add_le_add (len_mono ?_) (len_mono ?_))
      · intro i
        unfold Q
        rw [abs_mul, abs_mul, abs_of_nonneg (bounds hx i).2.1, abs_of_nonneg (hw x hx i).2]
        exact mul_le_mul_of_nonneg_right (hw x hx i).1 (abs_nonneg _)
      · intro i
        rw [abs_mul, abs_of_nonneg (bounds hx i).2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) (bounds hx i).2.2)
  rw [integral_add (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at h2
  linarith

end Face
end CubeLocal
