-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SliceBound
public import Midpoint.SharpVariances

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

/-- Interpolation with the axis contact controls the loss of length in each section. -/
theorem B_contract (hK : Inside K) (hc : contacts K) (i : Fin n)
    {x : Space n} (hx : 0 < B K i x) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    1 - B K i (r • x) ≤ r * (1 - B K i x) := by
  have hy : Function.update x i (B K i x) ∈ K := by
    change B K i x ∈ lineSet K i x
    rcases (hK.shape i x).2 with h | h
    · linarith [h.2]
    rw [h]
    exact ⟨by linarith,le_rfl⟩
  have h := hK.body.convex hy (hc i) hr (sub_nonneg.mpr hr') (by ring)
  have he : r • Function.update x i (B K i x) + (1-r) • Pi.single i 1 =
      Function.update (r • x) i (r * B K i x + (1-r)) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [he] at h
  change r*B K i x+(1-r) ∈ lineSet K i (r • x) at h
  rcases (hK.shape i (r • x)).2 with hh | hh
  · simp [hh.1] at h
  rw [hh] at h
  linarith [h.2]

theorem resampling_loss (hK : Inside K) :
    (1-loss K)*loss K ≤ ∑ i, ∫ x, B K i x * (1-B K i x) ∂Face.μ n := by
  have h := resampling_charge hK.body.compact.measurableSet
  rw [mass_loss hK.body hK.sub,sub_sub_cancel] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [retention_inside hK]
  have hi := (B_L2 hK (ν := Face.μ n) i).integrable one_le_two
  rw [average_line hK.body.compact.measurableSet i (f := fun x => 1-B K i x)
    (measurable_const.sub (B_meas hK.body i)) ((integrable_const _).sub hi)
    (fun x u => by rw [B_update]),retention_inside hK]

theorem cost_coercive (hK : Inside K) (i : Fin n) (x : Space n) :
    3/10 * B K i x * (1-B K i x) * D (1-B K i x) ≤ lineCost K i x := by
  obtain ⟨hb,hb'⟩ := hK.range i x
  rw [lineCost,D_eq]
  linarith [U_coercive hb hb']

theorem cost_nonnegative (hK : Inside K) (i : Fin n) (x : Space n) :
    0 ≤ lineCost K i x := by
  obtain ⟨ha,hb⟩ := hK.range i x
  have hd := D_nonneg (sub_nonneg.mpr hb) (sub_le_self 1 ha)
  exact le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha)
    (sub_nonneg.mpr hb)) hd) (cost_coercive hK i x)

theorem length_difference {b r r₀ : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : r ≤ 1) (hl : 1/2 ≤ r₀) (hl' : r₀ ≤ 1) :
    min r (b/r₀) - min r b ≤ min (2*(1-r₀)*b) (2*b*(1-b)) := by
  have hp : 0 < r₀ := by linarith
  have hh : b/r₀ - b ≤ 2*(1-r₀)*b := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hl') hb)
      (show 0 ≤ 2*r₀-1 by linarith)]
  rcases le_total r b with h | h
  · rw [min_eq_left h]
    exact (sub_nonpos.mpr (min_le_left _ _)).trans
      (le_min (by have := sub_nonneg.mpr hl'; positivity)
        (by have := sub_nonneg.mpr hb'; positivity))
  rw [min_eq_right h]
  have ha := min_le_right r (b/r₀)
  have h₁ := min_le_left r (b/r₀)
  refine le_min (by linarith) ?_
  rcases le_total b (1/2) with h₂ | h₂ <;> nlinarith

end Midpoint
