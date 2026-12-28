-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Smooth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

variable {f : Space n → ℝ}

theorem slice_zero (i : Fin n) {F : Density n} (h : Continuous F)
    (hs : ∀ x ∈ cube n, x i = 0 → (∫ t in (-1 : ℝ)..1, F (ray x (e i) t)) = 0) :
    (∫ x, F x ∂μ n) = 0 := by
  refine le_antisymm ?_ (slice i h fun x hx hi => (hs x hx hi).ge)
  have hl := slice i (F := fun x => -F x) h.neg (by
    intro x hx hi; rw [intervalIntegral.integral_neg, hs x hx hi, neg_zero])
  rwa [integral_neg, neg_nonneg] at hl

theorem Smooth.trace_coord (h : Smooth f) (i : Fin n) :
    (∫ x, H f x i i ∂μ n) = ∫ x, 4 * ((3 * x i ^ 2 - 1) * f x) ∂μ n := by
  have hc := h.cont
  let F := fun x => H f x i i - 4 * ((3 * x i ^ 2 - 1) * f x)
  have hH := h.cH i i
  have hF : Continuous F := by unfold F; fun_prop
  rw [← sub_eq_zero, ← integral_sub (int hH) (int (by fun_prop))]
  apply slice_zero i hF
  intro x _ hi
  let y := ray x (e i)
  let P := fun t => (1 - t^2)^2 * grad f (y t) i + 4*t*(1-t^2)*f (y t)
  have hd (t : ℝ) : HasDerivAt P (F (y t)) t := by
    have hw := (hasDerivAt_id' t).pow 2 |>.const_sub 1
    have hg := along (f := fun z => grad f z i) (x := x) (d := e i) (t := t) (h.dgrad i _)
    have hu := along (f := f) (x := x) (d := e i) (t := t) (h.diff _)
    convert! (((hw.pow 2).mul hg).add ((((hasDerivAt_id' t).const_mul 4).mul hw).mul hu)) using 1
    simp only [F, H, W, y, ray_i hi, grad, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply]
    ring
  have hy : Continuous y := by unfold y ray; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hF.comp hy).intervalIntegrable _ _)]
  norm_num [P]

theorem Smooth.trace (h : Smooth f) : (∫ x, trH f x ∂μ n) = 4 * L f := by
  have hc := h.cont
  unfold trH L
  rw [← sum_int (fun i x => H f x i i) (fun i => h.cH i i)]
  simp_rw [h.trace_coord]
  rw [sum_int (fun (i : Fin n) (x : Space n) => 4 * ((3 * x i ^ 2 - 1) * f x))
    (by intro; fun_prop), ← integral_const_mul]
  congr 1
  ext x
  simp [D, sqNorm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]

theorem Smooth.L_nn (h : Smooth f) : 0 ≤ L f := by
  have h0 : 0 ≤ ∫ x, trH f x ∂μ n := integral_nonneg h.tr_nn
  rw [h.trace] at h0
  linarith

end Face
end CubeLocal
