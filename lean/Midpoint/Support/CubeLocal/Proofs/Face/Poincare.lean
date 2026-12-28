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

variable {F : Space n → ℝ}

theorem energy_cont (h : ContDiff ℝ 1 F) (i : Fin n) :
    Continuous fun x => weighted x (grad F x) i :=
  (cont_W i).mul ((contDiff_one_iff_fderiv.mp h).2.clm_apply continuous_const)

theorem axis_poincare (h : ContDiff ℝ 1 F) (i : Fin n) :
    (∫ x, (F x - F (Function.update x i 0))^2 ∂μ n) ≤
      4 * ∫ x, weighted x (grad F x) i ^ 2 ∂μ n := by
  have hc := h.continuous
  have he := energy_cont h i
  have hu : Continuous fun x : Space n => Function.update x i (0:ℝ) := by
    apply continuous_pi; intro j
    by_cases hj : j = i
    · subst j; simp; fun_prop
    · simp [hj]; fun_prop
  let G := fun x => 4 * weighted x (grad F x) i ^ 2 - (F x - F (Function.update x i 0))^2
  have hg : Continuous G := by unfold G; fun_prop
  rw [← integral_const_mul, ← sub_nonneg,
    ← integral_sub (int (by fun_prop)) (int (by fun_prop))]
  apply slice i hg
  intro x _ hi
  let y := ray x (e i)
  let g := fun t => F (y t) - F x
  let P := fun c t => 2 * (c-t) * g t ^ 2
  have cy : Continuous y := by unfold y ray; fun_prop
  have cg : Continuous g := (hc.comp cy).sub continuous_const
  have cp (c : ℝ) : Continuous (P c) := by unfold P; fun_prop
  have hu' (t : ℝ) : Function.update (y t) i 0 = x := by
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj,y,ray,e]
  have step (c t : ℝ) (ht : (c-t)^2 ≤ (1-t^2)^2) :
      ∃ d, HasDerivAt (P c) d t ∧ d ≤ G (y t) := by
    have hd : HasDerivAt g (grad F (y t) i) t :=
      (along (h.differentiable (by decide) (ray x (e i) t))).sub_const (F x)
    refine ⟨_, (((hasDerivAt_id' t).const_sub c).const_mul 2).mul (hd.pow 2), ?_⟩
    simp only [G, hu', weighted, W, show y t i = t from ray_i hi _, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    unfold g
    nlinarith only [sq_nonneg ((F (y t)-F x) - 2*(c-t)*grad F (y t) i),
      mul_le_mul_of_nonneg_right ht (sq_nonneg (grad F (y t) i))]
  have h1 := sub_le_int (cp (-1)) (hg.comp cy) ∅ (show (-1:ℝ) ≤ 0 by norm_num)
    (fun t ht _ => step _ t (by
      have ha : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg ha, abs_of_nonpos (by linarith [ht.1] : -1-t ≤ 0)]
      nlinarith [ht.1,ht.2]))
  have h2 := sub_le_int (cp 1) (hg.comp cy) ∅ (show (0:ℝ) ≤ 1 by norm_num)
    (fun t ht _ => step _ t (by
      apply pow_le_pow_left₀ (by linarith [ht.2])
      nlinarith [ht.1,ht.2]))
  have hh := add_le_add h1 h2
  rw [intervalIntegral.integral_add_adjacent_intervals
    ((hg.comp cy).intervalIntegrable _ _) ((hg.comp cy).intervalIntegrable _ _)] at hh
  simpa [P,g,show y 0 = x by simp [y,ray],Function.comp_def] using hh

def join (t : ℝ) (x : Space n) : Space (n+1) := Fin.cons t x

@[fun_prop] theorem cjoin : Continuous (fun p : ℝ × Space n => join p.1 p.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp [join] <;> fun_prop

theorem join_int {f : Space (n+1) → ℝ} (h : Continuous f) :
    (∫ x, f x ∂μ (n+1)) = ∫ t, ∫ y, f (join t y) ∂μ n ∂marginal := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marginal) 0).symm
  have hi := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (int h)
  rw [μ, ← hp.integral_comp']
  refine (integral_prod _ hi).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, join, μ]

theorem join_rev {f : Space (n+1) → ℝ} (h : Continuous f) :
    (∫ x, f x ∂μ (n+1)) = ∫ y, ∫ t, f (join t y) ∂marginal ∂μ n := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marginal) 0).symm
  have hi := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (int h)
  rw [μ, ← hp.integral_comp']
  refine (integral_prod_symm _ hi).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, join, μ]

def avg (f : Space (n+1) → ℝ) (t : ℝ) := ∫ y, f (join t y) ∂μ n

theorem cavg {f : Space (n+1) → ℝ} (h : Continuous f) : Continuous (avg f) := by
  unfold avg
  simp_rw [μ_eq, integral_smul_measure, smul_eq_mul]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous
    (f := fun (t : ℝ) y => f (join t y)) (h.comp cjoin) (cube_body n).compact)

theorem join_diff (t : ℝ) : ContDiff ℝ 1 (join (n := n) t) := by
  rw [contDiff_pi]
  intro i
  cases i using Fin.cases <;> simp [join] <;> fun_prop

theorem join_grad {f : Space (n+1) → ℝ} (h : ContDiff ℝ 1 f) (t : ℝ) (y : Space n) (i : Fin n) :
    grad (f ∘ join t) y i = grad f (join t y) i.succ := by
  have he (a : ℝ) : join t (ray y (e i) a) = ray (join t y) (e i.succ) a := by
    ext j
    cases j using Fin.cases <;> simp [join,ray,e,Pi.single_apply]
  have hh := along (f := f ∘ join t) (x := y) (d := e i) (t := 0)
    ((h.comp (join_diff t)).differentiable (by decide) _)
  have hh' := along (f := f) (x := join t y) (d := e i.succ) (t := 0)
    (h.differentiable (by decide) _)
  simp only [Function.comp_apply, he] at hh
  have hd := hh.unique hh'
  simpa only [ray,zero_smul,add_zero,grad] using! hd

end Face
end CubeLocal
