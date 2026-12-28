-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open scoped Pointwise
variable {B : Mat n}

theorem rowsNorm (hB : smallRows t B) (x : Space n) (i : Fin n) :
    |B.mulVec x i| ≤ (32 * t) * ‖x‖ := by
  change |∑ j, B i j * x j| ≤ _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ j, |B i j| * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _)

theorem rows_bound (ht : 0 ≤ t) (hB : smallRows t B) (x : Space n) :
    ‖B.mulVec x‖ ≤ 32 * t * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => rowsNorm hB x i)

theorem theta_cube (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    theta i z ∈ cube (m+1) := by
  constructor <;> intro j <;> refine i.succAboveCases ?_ (fun k => ?_) j
  · norm_num [theta]
  · simpa [theta] using hz.1 k
  · norm_num [theta]
  · simpa [theta] using hz.2 k

theorem cube_closed (n : ℕ) : cube n = Metric.closedBall 0 1 := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  simp [cube, Pi.le_def, abs_le, forall_and]

theorem cube_norm {x : Space n} (hx : x ∈ cube n) : ‖x‖ ≤ 1 := by
  rw [cube_closed, Metric.mem_closedBall, dist_zero_right] at hx
  exact hx

theorem on_cube (ht : 0 ≤ t) (hB : smallRows t B) {x : Space n} (hx : x ∈ cube n) :
    ‖B.mulVec x‖ ≤ 32 * t :=
  (rows_bound ht hB x).trans (mul_le_of_le_one_right (by positivity) (cube_norm hx))

theorem add_inj (ht : 0 ≤ t) (hu : 32 * t < 1) (hB : smallRows t B) :
    Function.Injective (1 + B).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change (1 + B).mulVec x = 0 at hx
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hx
  have he : ‖B.mulVec x‖ = ‖x‖ := by rw [eq_neg_of_add_eq_zero_right hx, norm_neg]
  have hn := rows_bound ht hB x
  rw [he] at hn
  by_contra h
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) hu).not_ge hn

theorem make_frame (ht : 0 ≤ t) (hu : 32 * t < 1) (hB : B ∈ domain K t) :
    ∃ A : Frame n, (∀ x, A x = (1 + B).mulVec x) ∧ closeFrame t A ∧ equivariant K A := by
  have hb : Function.Surjective (1 + B).mulVecLin :=
    LinearMap.injective_iff_surjective.mp (add_inj ht hu hB.1)
  let A := LinearEquiv.ofBijective (1 + B).mulVecLin ⟨add_inj ht hu hB.1, hb⟩
  have he (x : Space n) : A x = (1 + B).mulVec x := rfl
  refine ⟨A, he, ?_, ?_⟩
  · intro x hx
    rw [he, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
    exact on_cube ht hB.1 hx
  · intro S hS hK x
    simp only [he, Matrix.add_mulVec, Matrix.one_mulVec, map_add, hB.2 S hS hK]

theorem inner_ball (ht : 0 ≤ t) (h : sandwiched K t) :
    Metric.closedBall 0 (1+t)⁻¹ ⊆ K := by
  intro x hx
  have hp : 0 < 1 + t := by positivity
  refine h.1 ⟨(1+t) • x, ?_, inv_smul_smul₀ hp.ne' _⟩
  rw [cube_closed, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact (mul_le_mul_of_nonneg_left hx hp.le).trans (mul_inv_cancel₀ hp.ne').le

theorem nhds (ht : 0 ≤ t) (h : sandwiched K t) : K ∈ 𝓝 (0 : Space n) :=
  mem_of_superset (Metric.closedBall_mem_nhds _ (by positivity : 0 < (1 + t)⁻¹)) (inner_ball ht h)

theorem gauge_bounds (ht : 0 ≤ t) (h : sandwiched K t) (x : Space n) :
    ‖x‖ ≤ gauge K x ∧ gauge K x ≤ (1 + t) * ‖x‖ := by
  have hlo := gauge_mono (absorbent_nhds_zero (nhds ht h)) h.2 x
  have hp : 0 < (1 + t)⁻¹ := by positivity
  have hhi := gauge_mono (absorbent_nhds_zero (Metric.closedBall_mem_nhds _ hp))
    (inner_ball ht h) x
  rw [cube_closed, gauge_closedBall zero_le_one, div_one] at hlo
  rw [gauge_closedBall hp.le, div_inv_eq_mul, mul_comm] at hhi
  exact ⟨hlo, hhi⟩

end Fit
end CubeLocal
