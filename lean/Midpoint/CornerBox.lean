-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerLaw
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
namespace Midpoint
variable {n : ℕ}

theorem row_det (hn : 0 < n) (A : Mat n) (hA : IsUnit A.det)
    (h : ∀ i, ∑ j, (A i j)^2 ≤ 1) : |A.det| ≤ 1 := by
  have he : (A*Aᴴ).det = A.det^2 := by rw [det_mul,det_conjTranspose,star_trivial,sq]
  have hp : (A*Aᴴ).PosDef :=
    (posSemidef_self_mul_conjTranspose A).posDef_iff_det_ne_zero.mpr
      (by rw [he]; exact pow_ne_zero _ hA.ne_zero)
  have ht : (A*Aᴴ).trace ≤ (n:ℝ) := by
    simpa [trace,Matrix.mul_apply, sq] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog := RadialGap.logdet_le_trace hp hn
  have hh := Real.log_nonpos (div_nonneg hp.posSemidef.trace_nonneg hn'.le)
    ((div_le_one hn').mpr ht)
  have hd := (Real.log_le_log_iff hp.det_pos zero_lt_one).mp
    (hlog.trans (by rw [Real.log_one]; exact mul_nonpos_of_nonneg_of_nonpos hn'.le hh))
  rw [he] at hd
  exact le_of_sq_le_sq (by simpa using hd) zero_le_one

theorem cut_ball {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ≤ 1/2)
    {x : Space n} (hx : ∑ k, (x k)^2 ≤ 1) : x ∈ cut i j a := by
  refine ⟨cube_mem.mpr fun k => ?_,?_⟩
  · have h₁ := (Finset.single_le_sum (f := fun l => (x l)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans hx
    exact le_of_sq_le_sq (by simpa using h₁) zero_le_one
  · have h := (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => (x k)^2) (Finset.subset_univ ({i,j} : Finset (Fin n)))
      (fun _ _ _ => sq_nonneg _)).trans hx
    rw [Finset.sum_pair hij] at h
    apply le_of_sq_le_sq _ (by linarith)
    rw [sq_abs]
    nlinarith [sq_nonneg (x i - x j)]

theorem cut_polar_norm {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ≤ 1/2)
    {v : Space n} (hv : v ∈ polarSet (cut i j a)) : ∑ k, (v k)^2 ≤ 1 := by
  let s := ∑ k, (v k)^2
  by_contra! h
  have hs : 1 < s := h
  have hs' : 0 < s := by linarith
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hs'
  have hr' : r^2 = s := Real.sq_sqrt hs'.le
  have hx : ∑ k, ((r⁻¹ • v) k)^2 ≤ 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,hr']
    exact le_of_eq (inv_mul_cancel₀ hs'.ne')
  have h' := (le_abs_self _).trans (hv _ (cut_ball hij ha hx))
  rw [dotProduct_smul,smul_eq_mul,show v ⬝ᵥ v = s by simp [s,dotProduct,sq],
    inv_mul_le_iff₀ hr,mul_one] at h'
  nlinarith

theorem cut_box {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ≤ 1/2) :
    boxVolume (cut i j a) = 2^n := by
  have hK := cut_body i j ha
  obtain ⟨T,hT,he⟩ := boxVolume_attained hK
  let A := LinearMap.toMatrix' T.symm.toLinearMap
  have hq : T.symm '' (cut i j a) ⊆ cube n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := hT hx
    simpa using hz
  have hu : IsUnit A.det := by
    unfold A
    rw [LinearMap.det_toMatrix',← LinearEquiv.coe_det]
    exact Units.isUnit _
  have hd := row_det (Fin.pos i) A hu (fun k =>
    cut_polar_norm hij ha (matrix_polar T.symm hq k))
  unfold A at hd
  rw [LinearMap.det_toMatrix'] at hd
  rw [← cube_vol]
  refine le_antisymm ?_ ?_
  · simpa using boxVolume_le (K := cut i j a) 0 (LinearEquiv.refl ℝ (Space n))
      (by simpa using cut_sub i j a)
  · rw [he]
    have he' := frame_cube_volume T.symm
    rw [LinearEquiv.symm_symm] at he'
    exact he'.ge.trans (mul_le_of_le_one_left measureReal_nonneg hd)

theorem cut_relative_loss (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    relativeLoss (cut i j a) = a^2/4 := by
  rw [relativeLoss,cut_box hij ha']
  exact cut_loss i j hij ha ha'

end Midpoint
