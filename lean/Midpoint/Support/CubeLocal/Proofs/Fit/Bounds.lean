-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Size
public import Midpoint.Support.CubeLocal.Proofs.Fit.Fixed

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

variable {S : Set (Space (m+1))} {B : Mat (m+1)}
open scoped NNReal

theorem radius_bound (ht : t ≤ radius (m+1)) :
    ((m:ℝ)+1) * t ≤ 1 / 1000000 ∧ t ≤ 1 / 1000000 := by
  unfold radius at ht
  push_cast at ht
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 1000000 * ((m:ℝ)+1))).mp ht
  refine ⟨by nlinarith, ht.trans ?_⟩
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) m)])

theorem theta_affine (i : Fin (m+1)) (x y : Space m) {a b : ℝ} (he : a + b = 1) :
    theta i (a • x + b • y) = a • theta i x + b • theta i y := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp [theta, he]
  · simp [theta]

theorem theta_lipschitz (i : Fin (m+1)) : LipschitzWith 1 (theta i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp [theta]
  · simpa [theta] using norm_le_pi_norm (x-y) k

theorem rem_convex (hk : Body S) (ht : 0 ≤ t) (h : sandwiched S t) (B : Mat (m+1))
    (i : Fin (m+1)) : ConvexOn ℝ univ (remainder S B i) := by
  have ha : Absorbent ℝ S := absorbent_nhds_zero (nhds ht h)
  refine ⟨convex_univ, fun x _ y _ a b h₁ h₂ he => ?_⟩
  simp only [remainder, theta_affine i x y he, Matrix.mulVec_add, Matrix.mulVec_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hh := gauge_add_le hk.convex ha (a • (1+B).mulVec (theta i x))
    (b • (1+B).mulVec (theta i y))
  rw [gauge_smul_of_nonneg h₁, gauge_smul_of_nonneg h₂] at hh
  simp only [smul_eq_mul] at hh
  linarith

theorem rem_lipschitz (hk : Body S) (ht : 0 ≤ t) (h : sandwiched S t) (B : Mat (m+1))
    (i : Fin (m+1)) : ∃ k : ℝ≥0, LipschitzWith k (remainder S B i) := by
  let A := (1+B).mulVecLin.toContinuousLinearMap
  have hl := A.lipschitzWith.comp (theta_lipschitz i)
  obtain ⟨_, hg⟩ := hk.convex.lipschitz_gauge (nhds ht h)
  exact ⟨_, (hg.comp hl).sub ((LipschitzWith.eval i).comp hl)⟩

theorem coord_error (ht : 0 ≤ t) (hB : smallRows t B) (i : Fin (m+1)) {z : Space m}
    (hz : z ∈ cube m) (j : Fin (m+1)) :
    |(1+B).mulVec (theta i z) j - theta i z j| ≤ 32*t := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, add_sub_cancel_left]
  exact (norm_le_pi_norm _ j).trans (on_cube ht hB (theta_cube i hz))

theorem gauge_theta_bounds (ht : 0 ≤ t) (hu : t ≤ radius (m+1)) (h : sandwiched S t)
    (hB : smallRows t B) (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    1 - 32*t ≤ (1+B).mulVec (theta i z) i ∧
    (1+B).mulVec (theta i z) i ≤ gauge S ((1+B).mulVec (theta i z)) ∧
    gauge S ((1+B).mulVec (theta i z)) ≤ 1 + 34*t := by
  have he := (abs_le.mp (coord_error ht hB i hz i)).1
  have hg := gauge_bounds ht h ((1+B).mulVec (theta i z))
  have hm : ‖(1+B).mulVec (theta i z)‖ ≤ 1 + 32*t := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    exact (norm_add_le _ _).trans
      (add_le_add (cube_norm (theta_cube i hz)) (on_cube ht hB (theta_cube i hz)))
  rw [show theta i z i = 1 by simp [theta]] at he
  refine ⟨by linarith, (le_abs_self _).trans ((norm_le_pi_norm _ i).trans hg.1), ?_⟩
  refine hg.2.trans ((mul_le_mul_of_nonneg_left hm (by linarith)).trans ?_)
  nlinarith [(radius_bound hu).2]

theorem remainder_bounds (ht : 0 ≤ t) (hu : t ≤ radius (m+1)) (h : sandwiched S t)
    (hB : smallRows t B) (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    0 ≤ remainder S B i z ∧ remainder S B i z ≤ 66*t := by
  obtain ⟨hl, hm, hh⟩ := gauge_theta_bounds ht hu h hB i hz
  unfold remainder
  constructor <;> linarith

theorem remainder_inner (ht : 0 ≤ t) (hu : t ≤ radius (m+1)) (h : sandwiched S t)
    (hB : smallRows t B) (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m)
    (hz' : ∀ j, |z j| ≤ 1 - 64*t) : remainder S B i z ≤ 2*t := by
  let x := (1+B).mulVec (theta i z)
  have hi : 1 - 32*t ≤ x i := (gauge_theta_bounds ht hu h hB i hz).1
  have hu' := (radius_bound hu).2
  have hh : ‖x‖ ≤ x i := by
    rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ x i)]
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x i)]
    · rw [Real.norm_eq_abs]
      have h₁ : |x (i.succAbove k) - z k| ≤ 32*t := by
        simpa [theta, x] using coord_error ht hB i hz (i.succAbove k)
      linarith [abs_sub_abs_le_abs_sub (x (i.succAbove k)) (z k), hz' k]
  have h₂ : x i ≤ 1 + 34*t := by
    obtain ⟨_, ha, hb⟩ := gauge_theta_bounds ht hu h hB i hz
    exact ha.trans hb
  have hg := (gauge_bounds ht h x).2.trans (mul_le_mul_of_nonneg_left hh (by linarith))
  change gauge S x - x i ≤ 2*t
  nlinarith [mul_le_mul_of_nonneg_left h₂ ht]

end Fit
end CubeLocal
