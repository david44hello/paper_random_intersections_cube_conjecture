-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Bounds
public import Midpoint.Support.CubeLocal.Proofs.Face.Slice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open Face

def core (m : ℕ) (u : ℝ) : Set (Space m) := {z | ∀ j, |z j| ≤ 1-u}

def move (g : Density m) (z : Space m) : Space m :=
  fun j => if 0 ≤ grad g z j then W z j / 4 else -(W z j / 4)

theorem moved (g : Density m) {z : Space m} (hz : z ∈ cube m) (j : Fin m) :
    |(z + move g z) j| ≤ (1 + |z j|) / 2 := by
  have hw := (bounds hz j).2.1
  have hs := abs_add_le (z j) (move g z j)
  have hd : |move g z j| = W z j / 4 := by
    unfold move
    split <;> simp [abs_of_nonneg (div_nonneg hw (by norm_num : (0:ℝ) ≤ 4))]
  rw [hd, W] at hs
  rw [Pi.add_apply]
  nlinarith [sq_nonneg (1 - |z j|), sq_abs (z j)]

theorem moved_cube (g : Density m) {z : Space m} (hz : z ∈ cube m) : z + move g z ∈ cube m := by
  have h (j : Fin m) : |(z + move g z) j| ≤ 1 := by linarith [moved g hz j, (bounds hz j).1]
  exact ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩

theorem moved_core (g : Density m) {z : Space m} (hz : z ∈ cube m)
    (hc : z ∈ core m (128*t)) : z + move g z ∈ core m (64*t) := by
  intro j
  linarith [moved g hz j, hc j]

def weightedSum (g : Density m) (z : Space m) :=
  ∑ j, |W z j ^ 2 * grad g z j|

theorem move_bound {g : Density m} (hc : ConvexOn ℝ univ g) {z : Space m}
    (hz : z ∈ cube m) (hd : DifferentiableAt ℝ g z) :
    weightedSum g z ≤ 4 * (g (z + move g z) - g z) := by
  let d := move g z
  have hcv : ConvexOn ℝ univ (fun t => g (ray z d t)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb he => ?_⟩
    have heq : ray z d (a • x + b • y) = a • ray z d x + b • ray z d y := by
      ext i
      simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(z i) * he
    dsimp only
    rw [heq]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb he
  have hdz : DifferentiableAt ℝ g (ray z d 0) := by simpa [ray] using hd
  have hs := hcv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one (along hdz)
  simp only [slope_def_field, ray, one_smul, zero_smul, add_zero, sub_zero, div_one] at hs
  have he : fderiv ℝ g z d = ∑ j, W z j * |grad g z j| / 4 := by
    conv => lhs; arg 2; rw [pi_eq_sum_univ' d]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    change d j * grad g z j = _
    unfold d move
    split
    · rw [abs_of_nonneg (by assumption)]; ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]; ring
  rw [he, ← Finset.sum_div] at hs
  have hw : weightedSum g z ≤ ∑ j, W z j * |grad g z j| := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (sq_le (bounds hz j).2.1 (bounds hz j).2.2) (abs_nonneg _)
  change weightedSum g z ≤ 4 * (g (z+d) - g z)
  linarith

end Fit
end CubeLocal
