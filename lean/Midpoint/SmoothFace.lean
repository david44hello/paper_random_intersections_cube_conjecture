-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Boundary

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.Face (Smooth grad ray e along)
open scoped Topology
namespace Midpoint

variable {n : ℕ} {f : Space n → ℝ}

theorem supporting_radial (hf : Smooth f) (x : Space n) :
    f x - f 0 ≤ ∑ i, x i * grad f x i := by
  have ht := (hf.convex_ray x (-x)).le_slope_of_hasDerivAt
    (mem_univ 0) (mem_univ 1) zero_lt_one (along (hf.diff _))
  simp only [slope_def_field, ray, one_smul, zero_smul, add_zero, add_neg_cancel,
    sub_zero, div_one, map_neg] at ht
  have he : fderiv ℝ f x x = ∑ i, x i * grad f x i := by
    conv => lhs; arg 2; rw [pi_eq_sum_univ' x]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    rfl
  linarith

def factor (n : ℕ) : ℝ := 4 * n + 1

def lineTerm (f : Space n → ℝ) (i : Fin n) (x : Space n) : ℝ :=
  (factor n + 1) * (f x * W (x i)) -
    3/10 * (factor n * common x * (x i * grad f x i) + f x * (reward i x - capped i x))

theorem lineTerm_cont (hf : Smooth f) (i : Fin n) : Continuous (lineTerm f i) := by
  have hc := hf.cont
  have hg := hf.cgrad i
  have hw := weight_continuous
  unfold lineTerm
  fun_prop

theorem lineTerm_nonneg (hf : Smooth f) (hn : ∀ x ∈ cube n, 0 ≤ f x) (i : Fin n) :
    0 ≤ ∫ x, lineTerm f i x ∂Face.μ n := by
  let p (x : Space n) := f x * W (x i) - 3/10 * common x * (x i) * grad f x i
  let q (x : Space n) := f x * W (x i) - 3/10 * capped i x * (x i) * grad f x i
  let r (x : Space n) := capped i x * x i * grad f x i + f x * (capped i x - reward i x)
  have he (x) : lineTerm f i x = factor n * p x + q x + 3/10 * r x := by
    unfold lineTerm p q r
    ring
  have hc := hf.cont
  have hg := hf.cgrad i
  have hw := weight_continuous
  have hp : Continuous p := by unfold p; fun_prop
  have hq : Continuous q := by unfold q; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hi := (Face.int hp).const_mul (factor n)
  have hi' : Integrable (fun x => factor n * p x + q x) (Face.μ n) := hi.add (Face.int hq)
  simp_rw [he]
  rw [integral_add hi' ((Face.int hr).const_mul (3/10)),
    integral_add hi (Face.int hq),integral_const_mul,integral_const_mul]
  exact add_nonneg (add_nonneg (mul_nonneg (by unfold factor; positivity) (common_gain hf i))
    (capped_gain hf i)) (mul_nonneg (by norm_num) (boundary_gain hf hn i))

theorem lineTerm_bound (hn : 0 < n) (hf : Smooth f) (h : ∀ x ∈ cube n, 0 ≤ f x)
    (x : Space n) (hx : x ∈ cube n) :
    (∑ i, lineTerm f i x) ≤ (factor n + 1) * (f x * ∑ i, W (x i)) -
      3/10 * (f x * D (faceDistance x) - factor n * f 0) := by
  have hq : 0 ≤ common x := Q_nonneg (face_nn hx) (face_one x)
  have hq1 : common x ≤ 1 := by
    have hle := Q_mono (face_nn hx) (face_one x) le_rfl
    simpa [common,Q,D] using hle
  have hf0 := h 0 (cube_mem.mpr (by simp))
  have hc : (∑ i, capped i x) ≤ 4 * n * common x := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => capped_common hx i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  have h1 := mul_le_mul_of_nonneg_left (supporting_radial hf x)
    (mul_nonneg (by unfold factor; positivity : 0 ≤ factor n) hq)
  have h2 := mul_le_mul_of_nonneg_left (reward_sum hn hx) (h x hx)
  have h3 := mul_le_mul_of_nonneg_left hc (h x hx)
  have h4 := mul_le_mul_of_nonneg_left hq1
    (mul_nonneg (by unfold factor; positivity : 0 ≤ factor n) hf0)
  simp only [lineTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold factor at *
  linarith only [h1,h2,h3,h4]

theorem smooth_face (hn : 0 < n) (hf : Smooth f) (h : ∀ x ∈ cube n, 0 ≤ f x) :
    3/10 * ((∫ x, f x * D (faceDistance x) ∂Face.μ n) - factor n * f 0) ≤
      (factor n + 1) * (∫ x, f x * ∑ i, W (x i) ∂Face.μ n) := by
  have hsum : 0 ≤ ∫ x, ∑ i, lineTerm f i x ∂Face.μ n := by
    rw [← Face.sum_int _ (lineTerm_cont hf)]
    exact Finset.sum_nonneg fun i _ => lineTerm_nonneg hf h i
  have hw : Continuous (fun x : Space n => f x * ∑ i, W (x i)) :=
    hf.cont.mul (continuous_finsetSum _ fun i _ => weight_continuous.comp (continuous_apply i))
  have hd : Continuous (fun x : Space n => f x * D (faceDistance x)) :=
    hf.cont.mul (D_cont.comp faceDistance_cont)
  have hw' := (Face.int hw).const_mul (factor n + 1)
  have hd' : Integrable (fun x => f x * D (faceDistance x) - factor n * f 0) (Face.μ n) :=
    (Face.int hd).sub (integrable_const (factor n * f 0))
  have hle := Face.mono (continuous_finsetSum _ fun i _ => lineTerm_cont hf i)
    ((continuous_const.mul hw).sub (continuous_const.mul (hd.sub continuous_const)))
    (lineTerm_bound hn hf h)
  have hg := hsum.trans hle
  simp only [Pi.mul_apply, Pi.sub_apply] at hg
  rw [integral_sub hw' (hd'.const_mul (3/10)), integral_const_mul, integral_const_mul,
    integral_sub (Face.int hd) (integrable_const _)] at hg
  simpa using sub_nonneg.mp hg

end Midpoint
