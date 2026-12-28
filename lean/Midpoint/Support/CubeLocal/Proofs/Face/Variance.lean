-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Poincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

variable {f : Space (n+1) → ℝ}

theorem cupdate : Continuous (fun x : Space (n+1) => Function.update x 0 (0:ℝ)) := by
  apply continuous_pi; intro i
  by_cases hi : i = 0
  · subst i; simp; fun_prop
  · simp [hi]; fun_prop

/-- Tensorization using the value at zero as the comparison constant in
the first variable. Only the other variables need to be averaged. -/
theorem split_var (h : Continuous f) :
    (∫ x, (f x - ∫ y, f y ∂μ (n+1))^2 ∂μ (n+1)) ≤
      (∫ x, (f x - f (Function.update x 0 0))^2 ∂μ (n+1)) +
        ∫ x, (f x - avg f (x 0))^2 ∂μ (n+1) := by
  let c := ∫ y, f y ∂μ (n+1)
  let a := fun x : Space (n+1) => avg f (x 0)
  let b := fun x : Space (n+1) => f (Function.update x 0 0)
  have ha := cavg h
  have hA : Continuous a := ha.comp (continuous_apply 0)
  have hB : Continuous b := h.comp cupdate
  have hz : (∫ t, avg f t - c ∂marginal) = 0 := by
    have hi : Integrable (avg f) marginal :=
      (ha.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).smul_measure (by finiteness)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      show c = ∫ t, avg f t ∂marginal from join_int h, sub_self]
  have ho : (∫ x, (a x - c)*(b x - c) ∂μ (n+1)) = 0 := by
    rw [join_rev (by fun_prop)]
    have hj (t : ℝ) (y : Space n) : Function.update (join t y) 0 0 = join 0 y := by
      ext i; cases i using Fin.cases <;> simp [join]
    have he (t : ℝ) (y : Space n) : join t y 0 = t := rfl
    simp only [a,b,hj,he,integral_mul_const,hz,zero_mul,integral_zero]
  have hi := mono (F := fun x => (f x - c)^2)
    (G := fun x => (f x - b x)^2 + (f x - a x)^2 + 2*((a x - c)*(b x - c)))
    (by fun_prop) (by fun_prop) fun x _ => by
      nlinarith only [sq_nonneg (f x - a x - b x + c)]
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_add (int (by fun_prop)) (int (by fun_prop)), integral_const_mul, ho, mul_zero,
    add_zero] at hi
  exact hi

theorem rest_var (h : ContDiff ℝ 1 f) (ih : Variance n) :
    (∫ x, (f x - avg f (x 0))^2 ∂μ (n+1)) ≤
      4 * ∫ x, ∑ i : Fin n, weighted x (grad f x) i.succ ^ 2 ∂μ (n+1) := by
  have hc := h.continuous
  have ha := cavg hc
  have he := energy_cont h
  let U := fun x => (f x - avg f (x 0))^2
  let V := fun x => 4 * ∑ i : Fin n, weighted x (grad f x) i.succ ^ 2
  have hu : Continuous U := by unfold U; fun_prop
  have hv : Continuous V := by unfold V; fun_prop
  rw [← integral_const_mul, ← sub_nonneg, ← integral_sub (int hv) (int hu)]
  change 0 ≤ ∫ x, V x - U x ∂μ (n+1)
  rw [join_int (hv.fun_sub hu)]
  apply integral_nonneg
  intro t
  have hj := (join_diff (n := n) t).continuous
  change 0 ≤ ∫ y, V (join t y) - U (join t y) ∂μ n
  rw [integral_sub (int (F := fun y => V (join t y)) (hv.comp hj))
    (int (F := fun y => U (join t y)) (hu.comp hj)), sub_nonneg]
  have hh := ih _ (h.comp (join_diff t))
  have heq (y : Space n) (i : Fin n) :
      weighted y (grad (f ∘ join t) y) i = weighted (join t y) (grad f (join t y)) i.succ := by
    simp only [weighted, join_grad h, W]; simp [join]
  simp only [sqNorm, heq] at hh
  unfold V
  rw [integral_const_mul]
  exact hh

theorem variance (n : ℕ) : Variance n := by
  induction n with
  | zero =>
    intro F _
    have hu (x : Space 0) : F x = F 0 := congrArg F (Subsingleton.elim _ _)
    simp [sqNorm,hu]
  | succ n ih =>
    intro F h
    have ha := axis_poincare h 0
    have hb := rest_var h ih
    have he := energy_cont h
    refine (split_var h.continuous).trans ((add_le_add ha hb).trans_eq ?_)
    simp only [sqNorm, Fin.sum_univ_succ]
    rw [integral_add (int (by fun_prop)) (int (by fun_prop)), mul_add]

end Face
end CubeLocal
