-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Midpoint.Support.CubeLocal.Proofs.Face.Slice

@[expose] public section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

variable {f : Density n}

structure Smooth (f : Density n) : Prop where
  c2 : ContDiff ℝ 2 f
  cv : ConvexOn ℝ univ f

namespace Smooth

theorem diff (h : Smooth f) : Differentiable ℝ f := h.c2.differentiable (by decide)
theorem cont (h : Smooth f) : Continuous f := h.c2.continuous
theorem c1 (h : Smooth f) : ContDiff ℝ 1 (fderiv ℝ f) := h.c2.fderiv_right (by decide)
theorem dgrad (h : Smooth f) (i : Fin n) : Differentiable ℝ (fun x => grad f x i) :=
  (h.c1.clm_apply (g := fun _ => e i) contDiff_const).differentiable (by decide)
theorem cgrad (h : Smooth f) (i : Fin n) : Continuous (fun x => grad f x i) :=
  (h.dgrad i).continuous

theorem second (h : Smooth f) (x d v : Space n) :
    fderiv ℝ (fun z => fderiv ℝ f z d) x v = fderiv ℝ (fderiv ℝ f) x v d := by
  rw [(((h.c1.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const d x (𝕜 := ℝ))).fderiv]
  simp

theorem H_eq (h : Smooth f) (x : Space n) (i j : Fin n) :
    H f x i j = fderiv ℝ (fderiv ℝ f) x (W x j • e j) (W x i • e i) := by
  simp [H, grad, h.second]
  ring

theorem cH (h : Smooth f) (i j : Fin n) : Continuous (fun x => H f x i j) := by
  simp_rw [h.H_eq]
  have hc := (contDiff_one_iff_fderiv.mp h.c1).2
  fun_prop

theorem ctr (h : Smooth f) : Continuous (trH f) :=
  continuous_finsetSum _ (fun i _ => h.cH i i)

theorem convex_ray (h : Smooth f) (x d : Space n) :
    ConvexOn ℝ univ (fun t => f (ray x d t)) := by
  refine ⟨convex_univ, fun a _ b _ u v hu hv huv => ?_⟩
  have he : ray x d (u • a + v • b) = u • ray x d a + v • ray x d b := by
    ext i
    simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(x i) * huv
  dsimp only
  rw [he]
  exact h.cv.2 (mem_univ _) (mem_univ _) hu hv huv

theorem slopes (h : Smooth f) {δ : ℝ} (ho : Osc f δ) {x : Space n} (hx : x ∈ cube n) :
    ∑ i, W x i * |grad f x i| ≤ 2 * δ := by
  let d : Space n := fun i => if 0 ≤ grad f x i then W x i / 2 else -(W x i / 2)
  have hb (i : Fin n) : |x i + d i| ≤ 1 := by
    have hw := (bounds hx i).2.1
    have hd : |d i| = W x i / 2 := by
      unfold d
      split <;> simp [abs_of_nonneg (div_nonneg hw (by norm_num : (0:ℝ) ≤ 2))]
    have hs := abs_add_le (x i) (d i)
    rw [hd, W] at hs
    nlinarith [sq_nonneg (1 - |x i|), sq_abs (x i)]
  have hm : x + d ∈ cube n := ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have ht := (h.convex_ray x d).le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one
    (along (h.diff _))
  simp only [slope_def_field, ray, one_smul, zero_smul, add_zero, sub_zero, div_one] at ht
  have he : fderiv ℝ f x d = ∑ i, W x i * |grad f x i| / 2 := by
    conv => lhs; arg 2; rw [pi_eq_sum_univ' d]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    change d i * grad f x i = _
    unfold d
    split
    · rw [abs_of_nonneg (by assumption)]; ring
    · rw [abs_of_neg (by exact lt_of_not_ge (by assumption))]; ring
  rw [he, ← Finset.sum_div] at ht
  linarith [ho x hx _ hm]

theorem hess_nn (h : Smooth f) (x v : Space n) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  have hg (t : ℝ) := along (f := f) (x := x) (d := v) (t := t) (h.diff _)
  have hm : Monotone (fun t => fderiv ℝ f (ray x v t) v) := by
    intro a b hab
    dsimp only
    rw [← (hg a).deriv, ← (hg b).deriv]
    exact (h.convex_ray x v).monotoneOn_deriv (fun t _ => (hg t).differentiableAt)
      (mem_univ _) (mem_univ _) hab
  have hd := along (f := fun z => fderiv ℝ f z v) (x := x) (d := v) (t := 0)
    ((h.c1.clm_apply (g := fun _ => v) contDiff_const).differentiable (by decide) _)
  have hn := hm.deriv_nonneg (x := 0)
  rw [hd.deriv, h.second] at hn
  simpa [ray] using hn

theorem diag_nn (h : Smooth f) (x : Space n) (i : Fin n) : 0 ≤ H f x i i := by
  rw [h.H_eq]; exact h.hess_nn _ _
theorem tr_nn (h : Smooth f) (x : Space n) : 0 ≤ trH f x :=
  Finset.sum_nonneg fun i _ => h.diag_nn x i
theorem minor (h : Smooth f) (x : Space n) (i j : Fin n) :
    H f x i j ^ 2 ≤ H f x i i * H f x j j := by
  let T := fderiv ℝ (fderiv ℝ f) x
  have sym : ∀ v w, T v w = T w v := h.c2.contDiffAt.isSymmSndFDerivAt (by simp)
  have aux (v w : Space n) : T w v ^ 2 ≤ T v v * T w w := by
    have hp (r : ℝ) : 0 ≤ T v v * (r*r) + 2 * T w v * r + T w w := by
      have hn : 0 ≤ T (r • v + w) (r • v + w) := h.hess_nn _ _
      simp [sym v w] at hn
      nlinarith
    have hh := discrim_le_zero hp
    unfold discrim at hh
    nlinarith
  simp only [h.H_eq]
  exact aux _ _

theorem frob (h : Smooth f) (x : Space n) :
    ∑ i, ∑ j, H f x i j ^ 2 ≤ trH f x ^ 2 := by
  unfold trH
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h.minor x i j

theorem row (h : Smooth f) (x : Space n) (i : Fin n) : len (H f x i) ≤ trH f x := by
  rw [← sq_le_sq₀ (len_nn _) (h.tr_nn _), len_sq]
  exact (Finset.single_le_sum (f := fun k => ∑ j, H f x k j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (h.frob x)

end Smooth

end Face
end CubeLocal
