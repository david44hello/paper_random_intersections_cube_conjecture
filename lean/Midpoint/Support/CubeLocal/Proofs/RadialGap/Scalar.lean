-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

/-- Signed radial primitive for the deficit of the j-th moment. -/
def H (j : ℕ) (y : ℝ) : ℝ := (1 - ((1 + y) ^ j)⁻¹) / j

def P (j : ℕ) (y : ℝ) : ℝ := ((1 + y) ^ j)⁻¹

variable {n j : ℕ} {δ y : ℝ}

@[simp] theorem H_zero (j : ℕ) : H j 0 = 0 := by simp [H]

theorem mul_H (hj : 0 < j) (y : ℝ) : j * H j y = 1 - P j y := by
  unfold H P
  exact mul_div_cancel₀ _ (by positivity)

theorem hasDerivAt_P (hj : 0 < j) (hy : 0 < 1 + y) :
    HasDerivAt (P j) (- (j : ℝ) * P (j+1) y) y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hd := (((hasDerivAt_id' y).const_add (1 : ℝ)).pow (k+1)).inv (by
    exact (pow_pos hy (k+1)).ne')
  change HasDerivAt (fun x : ℝ => ((1 + x) ^ (k+1))⁻¹) _ y
  convert hd using 1
  simp only [Pi.pow_apply, P, Nat.succ_sub_one, pow_succ, Nat.cast_succ]
  field_simp

theorem hasDerivAt_H (hj : 0 < j) (hy : 0 < 1 + y) :
    HasDerivAt (H j) (P (j+1) y) y := by
  convert ((hasDerivAt_P hj hy).const_sub 1).div_const (j : ℝ) using 1
  · rfl
  · field_simp

/-- Smallness at the scale of one face. -/
structure Small (n : ℕ) (δ : ℝ) : Prop where
  dim : 2 ≤ n
  nonneg : 0 ≤ δ
  size : (n : ℝ) * δ ≤ 68 / 1000000

theorem small_of_radius {t : ℝ} (hn : 2 ≤ n) (ht : 0 ≤ t) (hr : t ≤ radius n) :
    Small n (68*t) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  unfold radius at hr
  rw [le_div_iff₀ (by positivity)] at hr
  exact ⟨hn, by positivity, by linarith⟩

namespace Small
variable (h : Small n δ)
include h

theorem n_pos : 0 < n := by have := h.dim; omega
theorem n_cast : (2:ℝ) ≤ n := by exact_mod_cast h.dim

theorem delta_le : δ ≤ 34 / 1000000 := by
  nlinarith [h.n_cast, h.size, h.nonneg]

theorem base_pos (hy : |y| ≤ δ) : 0 < 1 + y := by
  linarith [(abs_le.mp hy).1, h.delta_le]

/-- Bernoulli's inequality on the base and its reciprocal suffices for all powers. -/
theorem power_bounds (hj : j ≤ n + 4) (hy : |y| ≤ δ) :
    1 - (j:ℝ)*δ ≤ P j y ∧ P j y ≤ 101 / 100 := by
  have hb := h.base_pos hy
  have hd := h.delta_le
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hc : (j:ℝ) ≤ (n:ℝ)+4 := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_right hc h.nonneg
  constructor
  · have hrec : -δ ≤ (1+y)⁻¹ - 1 := by
      rw [le_sub_iff_add_le, ← one_div, le_div_iff₀ hb]
      nlinarith [mul_le_mul_of_nonneg_left hl h.nonneg, mul_le_mul_of_nonneg_left hu h.nonneg,
        mul_le_mul_of_nonneg_left hu (show 0 ≤ 1 - δ by linarith)]
    have he := one_add_mul_le_pow (show -2 ≤ (1+y)⁻¹ - 1 by linarith) j
    rw [show 1 + ((1+y)⁻¹ - 1) = (1+y)⁻¹ by ring, inv_pow] at he
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg (α := ℝ) j)]) he
  · have he := one_add_mul_le_pow (show -2 ≤ y by linarith) j
    unfold P
    rw [← one_div, div_le_iff₀ (pow_pos hb _)]
    linarith [h.size, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)]

omit h in
private theorem minimum_at_zero {F g : ℝ → ℝ} (hy : |y| ≤ δ)
    (hd : ∀ x, |x| ≤ δ → HasDerivAt F (x * g x) x)
    (hg : ∀ x, |x| ≤ δ → 0 ≤ g x) : F 0 ≤ F y := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  rcases lt_trichotomy y 0 with hlt|rfl|hlt
  · have hx : ∀ x ∈ Icc y 0, |x| ≤ δ := fun x h => abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F (fun x => x * g x) hlt
      (fun x h => (hd x (hx x h)).continuousAt.continuousWithinAt)
      (fun x h => hd x (hx x (Ioo_subset_Icc_self h)))
    have hn := mul_nonpos_of_nonpos_of_nonneg hc.2.le (hg c (hx c (Ioo_subset_Icc_self hc)))
    rw [he, div_nonpos_iff] at hn
    rcases hn with hh|hh <;> linarith [hh.1, hh.2]
  · exact le_rfl
  · have hx : ∀ x ∈ Icc 0 y, |x| ≤ δ := fun x h => abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F (fun x => x * g x) hlt
      (fun x h => (hd x (hx x h)).continuousAt.continuousWithinAt)
      (fun x h => hd x (hx x (Ioo_subset_Icc_self h)))
    have hn := mul_nonneg hc.1.le (hg c (hx c (Ioo_subset_Icc_self hc)))
    rw [he, le_div_iff₀ (by linarith)] at hn
    linarith

theorem difference (hy : |y| ≤ δ) :
    0 ≤ H n y - H (n+2) y ∧ H n y - H (n+2) y ≤ 2*y^2 := by
  let g := fun x => (2+x) * P (n+3) x
  have hd (x : ℝ) (hx : |x| ≤ δ) :
      HasDerivAt (fun z => H n z - H (n+2) z) (x * g x) x := by
    have hp := h.base_pos hx
    convert (hasDerivAt_H h.n_pos hp).sub (hasDerivAt_H (by omega : 0 < n+2) hp) using 1
    simp only [g, P, pow_succ]
    field_simp
    ring
  have hb (x : ℝ) (hx : |x| ≤ δ) : 0 ≤ g x ∧ g x ≤ 4 := by
    have hp := h.base_pos hx
    have h2 : 0 ≤ 2+x := by linarith
    exact ⟨mul_nonneg h2 (by unfold P; positivity),
      (mul_le_mul_of_nonneg_left (h.power_bounds (by omega : n+3 ≤ n+4) hx).2 h2).trans
        (by linarith [(abs_le.mp hx).2, h.delta_le])⟩
  have hlo := minimum_at_zero hy hd (fun x hx => (hb x hx).1)
  have hhi := minimum_at_zero (F := fun z => 2*z^2 - (H n z - H (n+2) z))
    (g := fun x => 4 - g x) hy (fun x hx => by
      convert (((hasDerivAt_id' x).pow 2).const_mul 2).sub (hd x hx) using 1
      norm_num
      ring) (fun x hx => sub_nonneg.mpr (hb x hx).2)
  simp only [H_zero] at hlo hhi
  constructor <;> linarith

theorem abs_power_sub_one (hy : |y| ≤ δ) : |P n y - 1| ≤ 2*n*|y| := by
  have hd (x : ℝ) (hx : |x| ≤ δ) := hasDerivAt_P h.n_pos (h.base_pos hx)
  have hb (x : ℝ) (hx : |x| ≤ δ) : ‖-(n : ℝ) * P (n+1) x‖ ≤ 2*n := by
    have hp := h.base_pos hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (show 0 ≤ P (n+1) x by unfold P; positivity)]
    nlinarith [(h.power_bounds (by omega : n+1 ≤ n+4) hx).2, h.n_cast]
  have he := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x (abs_le.mpr hx)).hasDerivWithinAt)
    (fun x hx => hb x (abs_le.mpr hx)) (show (0:ℝ) ∈ Icc (-δ) δ from abs_le.mp (by simpa using h.nonneg))
    (show y ∈ Icc (-δ) δ from abs_le.mp hy)
  simpa [Real.norm_eq_abs, P] using he

end Small

end RadialGap
end CubeLocal
