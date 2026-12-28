-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LinePrimitive
public import Midpoint.EndpointCDF

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ}

/-- An auxiliary density. Normalization will be kept as an explicit scalar. -/
structure SmoothPositive (q : Density n) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) q
  pos : ∀ x, 0 < q x

def Rect.mass (R : Rect n) (q : Density n) := ∫ x in R.region, q x

def Rect.cond (R : Rect n) (q : Density n) (i : Fin n) (x : Space n) :=
  R.marginal q (i.val+1) x / (R.side i * R.marginal q i.val x)

def Rect.cdf (R : Rect n) (q : Density n) (i : Fin n) :=
  primitive (R.lo i) i (R.cond q i)

def Rect.coord (R : Rect n) (q : Density n) (i : Fin n) (x : Space n) :=
  2 * R.cdf q i x - 1

variable (R : Rect n) {q : Density n}

theorem Rect.mpos (hq : SmoothPositive q) (k : ℕ) (x : Space n) : 0 < R.marginal q k x :=
  R.marginal_pos hq.smooth.continuous hq.pos k x

theorem Rect.mass_pos (hq : SmoothPositive q) : 0 < R.mass q := by
  rw [Rect.mass,R.integral,← R.marginal_zero q 0]
  exact mul_pos R.size_pos (R.mpos hq 0 0)

theorem Rect.cond_pos (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    0 < R.cond q i x := div_pos (R.mpos hq _ x) (mul_pos (R.side_pos i) (R.mpos hq _ x))

theorem Rect.cond_smooth (hq : SmoothPositive q) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.cond q i) :=
  (R.marginal_smooth hq.smooth _).div
    (contDiff_const.mul (R.marginal_smooth hq.smooth i.val))
    (fun x => (mul_pos (R.side_pos i) (R.mpos hq _ x)).ne')

theorem Rect.cdf_smooth (hq : SmoothPositive q) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.cdf q i) :=
  primitive_smooth (R.cond_smooth hq i) _ _

theorem Rect.coord_smooth (hq : SmoothPositive q) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.coord q i) :=
  (contDiff_const.mul (R.cdf_smooth hq i)).sub contDiff_const

theorem Rect.cond_avg (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    (∫ u in R.lo i..R.hi i, R.cond q i (Function.update x i u)) = 1 := by
  have h := R.marginal_next hq.smooth.continuous i x
  rw [Rect.int_ν] at h
  simp_rw [Rect.cond,Rect.marginal_update _ _ _ i le_rfl]
  rw [intervalIntegral.integral_div]
  rw [div_eq_iff (mul_pos (R.side_pos i) (R.mpos hq i.val x)).ne',one_mul,mul_comm]
  exact (div_eq_iff (R.side_pos i).ne').mp h

theorem Rect.cdf_update (q : Density n) (i : Fin n) (x : Space n) (u : ℝ) :
    R.cdf q i (Function.update x i u) =
      ∫ z in R.lo i..u, R.cond q i (Function.update x i z) := by
  simp [Rect.cdf,primitive]

theorem Rect.cdf_later (q : Density n) {i j : Fin n} (h : i < j) (x : Space n) (v : ℝ) :
    R.cdf q i (Function.update x j v) = R.cdf q i x := by
  unfold Rect.cdf primitive
  rw [Function.update_of_ne h.ne]
  simp_rw [Function.update_comm h.ne',Rect.cond,
    R.marginal_update q (i.val+1) j h, R.marginal_update q i.val j (le_of_lt h)]

theorem Rect.coord_along (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    along (R.coord q i) i x = 2 * R.cond q i x := by
  have hh := along_line (R.coord_smooth hq i) i x (x i)
  have hd := along_line (R.cdf_smooth hq i) i x (x i)
  rw [Function.update_eq_self] at hh hd
  have he := hh.unique ((hd.const_mul 2).sub_const 1)
  rw [he,Rect.cdf,primitive_along (R.cond_smooth hq i)]

theorem Rect.coord_later (hq : SmoothPositive q) {i j : Fin n} (h : i < j)
    (x : Space n) : along (R.coord q i) j x = 0 := by
  have hd := along_line (R.coord_smooth hq i) j x (x j)
  rw [Function.update_eq_self] at hd
  have he : (fun t => R.coord q i (Function.update x j t)) = fun _ : ℝ => R.coord q i x := by
    simp [Rect.coord,R.cdf_later q h]
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

end Midpoint
