-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.First
public import Midpoint.Support.CubeLocal.Proofs.Face.Quadratic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

variable {f : Space n → ℝ} {δ : ℝ}

theorem Smooth.cError (h : Smooth f) : ContDiff ℝ 1 (error f) := by
  have hc : ContDiff ℝ 1 f := h.c2.of_le (by decide)
  unfold error
  fun_prop

theorem Smooth.mean_error (h : Smooth f) : (∫ x, error f x ∂μ n) = 0 := by
  have hf := h.cont
  unfold error
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
    integral_sub (int hf) (integrable_const _),
    ← sum_int (fun i x => β f i * x i) (by intro; fun_prop)]
  simp [integral_const_mul, coord_mean]

theorem Smooth.grad_error (h : Smooth f) (x : Space n) :
    weighted x (grad (error f) x) = residual f x := by
  let T : Space n →L[ℝ] ℝ := ∑ i, β f i • ContinuousLinearMap.proj i
  have hT (y : Space n) : T y = ∑ i, β f i * y i := by simp [T]
  have he : error f = fun y => (f y - ∫ z, f z ∂μ n) - T y := by
    ext; rw [hT]; rfl
  have hd := (((h.diff x).hasFDerivAt.sub_const (∫ z, f z ∂μ n)).fun_sub (T.hasFDerivAt (x := x)))
  ext i
  simp only [weighted, he, residual, grad, Pi.sub_apply]
  rw [hd.fderiv]
  simp [hT, e, Pi.single_apply]

theorem Smooth.cResid (h : Smooth f) : Continuous (residual f) := by
  have hc := h.cgrad
  unfold residual weighted
  simp only [Pi.sub_apply]
  fun_prop

theorem Smooth.first_value (h : Smooth f) (hc : CheegerBase n) :
    (∫ x, |error f x| ∂μ n) ≤ 10 * ∫ x, len (residual f x) ∂μ n := by
  have he := h.cError.continuous
  have hr := h.cResid
  obtain ⟨m,hm⟩ := center_exists (w := fun _ => 1) continuous_const (fun _ _ => zero_le_one) he
  have ht := hc (fun x => error f x - m) (fun x => len (residual f x))
    (he.sub continuous_const) (cont_len.comp hr) hm (by
      intro x _
      refine ⟨weighted x (grad (error f) x), fun i => ?_, by rw [one_mul, h.grad_error]⟩
      have hd := part_grad (h.cError.differentiable (by decide)) x i
      unfold Part at *
      exact hd.sub_const m)
  simp only [one_mul] at ht
  have hm' := abs_integral_le_integral_abs (μ := μ n) (f := fun x => error f x - m)
  rw [integral_sub (int he) (integrable_const _), h.mean_error, integral_const, probReal_univ,
    one_smul, zero_sub, abs_neg] at hm'
  have hh := mono he.abs ((he.sub (continuous_const (y := m))).abs.add (continuous_const (y := |m|)))
    (fun x _ => by simpa using abs_sub_le (error f x) m 0)
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  rw [integral_add (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hh
  linarith

theorem Smooth.estimates (h : Smooth f) (ho : Osc f δ)
    (hV : Variance n) (hBase : CheegerBase n) (hSq : CheegerSquare n) (hClip : CheegerClip n) :
    Estimates f δ := by
  have hq := h.quadratic ho hSq
  refine ⟨h.L_nn, hq, ?_, ?_⟩
  · have hp := hV _ h.cError
    simp only [h.mean_error, sub_zero, h.grad_error] at hp
    linarith
  · linarith [h.first_grad hClip, h.first_value hBase]

end Face
end CubeLocal
