-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Face

private theorem scalar_remainder {a H D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/4)
    (hh : 0 ≤ H) (hh' : H ≤ 1 - 2*a) (hd : 0 ≤ D) :
    0 ≤ 4*(1-H)*D^2 + (3/10:ℝ)^2 * H^2 + (6/5-8*a)*H*D := by
  have h₀ : 0 ≤ (3/10:ℝ)^2 * H^2 + (6/5)*H*D := by positivity
  have h₁ : 0 ≤ 2*(D-H/5)^2 + (H/10)^2 := by positivity
  have h₂ := mul_nonneg (sub_nonneg.mpr hh') (sq_nonneg D)
  have h₃ := mul_nonneg (show 0 ≤ 1-4*a by linarith) h₀
  have h₄ := mul_nonneg ha h₁
  linarith only [h₂, h₃, h₄]

/-- A pointwise inequality for the uniform interval with weight 1 − x².
The constants permit passage to the median inequality with constant five. -/
theorem direct_face_scalar {x y g : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (hg : 0 ≤ g) :
    (23/10 : ℝ) * (2 * |x-y| * g) ≤
      2 * (Real.sqrt ((x*(1-x))^2 + (23/10 : ℝ)^2 * g^2) - x*(1-x)) + 3/10 * (x-y)^2 := by
  let a := x*(1-x)
  let H := (x-y)^2
  let R := Real.sqrt (a^2 + (23/10:ℝ)^2 * g^2)
  let D := R - a
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hy0,hy1⟩ := hy
  have ha : 0 ≤ a := mul_nonneg hx0 (sub_nonneg.mpr hx1)
  have ha' : a ≤ 1/4 := by unfold a; nlinarith [sq_nonneg (x-1/2)]
  have hh : 0 ≤ H := sq_nonneg _
  have hh' : H ≤ 1-2*a := by
    unfold H a
    nlinarith [sq_nonneg (1-x-y), mul_nonneg hy0 (sub_nonneg.mpr hy1)]
  have hr : R^2 = a^2 + (23/10:ℝ)^2 * g^2 := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ D := by
    unfold D R
    exact sub_nonneg.mpr (Real.le_sqrt ha (by positivity) |>.mpr
      (le_add_of_nonneg_right (by positivity)))
  have he : D^2 + 2*a*D = (23/10:ℝ)^2 * g^2 := by
    unfold D
    linarith only [hr]
  have he' : ((23/10:ℝ) * (2 * |x-y| * g))^2 = 4*H*(D^2 + 2*a*D) := by
    rw [he]
    unfold H
    simp only [mul_pow, sq_abs]
    ring
  change _ ≤ 2*D + 3/10 * H
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [he']
  linarith only [scalar_remainder ha ha' hh hh' hd]

end Face
end CubeLocal
