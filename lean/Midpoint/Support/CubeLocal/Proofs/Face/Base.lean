-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

instance : IsProbabilityMeasure marginal where
  measure_univ := by
    simp [marginal, Real.volume_Icc]; norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

instance : IsProbabilityMeasure (μ n) := by unfold μ; infer_instance

theorem μ_eq (n : ℕ) : μ n = ((2 : ℝ≥0∞)⁻¹ ^ n) • volume.restrict (cube n) := by
  rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  simp [marginal, Measure.pi_pi, Finset.prod_mul_distrib]

theorem ae_cube (n : ℕ) : ∀ᵐ x ∂μ n, x ∈ cube n := by
  rw [μ_eq]
  exact (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _)

theorem int {F : Density n} (h : Continuous F) : Integrable F (μ n) := by
  rw [μ_eq]
  exact (h.continuousOn.integrableOn_compact (μ := volume) (cube_body n).compact).smul_measure
    (by finiteness)

theorem mono {F G : Density n} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x ∈ cube n, F x ≤ G x) : (∫ x, F x ∂μ n) ≤ ∫ x, G x ∂μ n :=
  integral_mono_ae (int hF) (int hG) ((ae_cube n).mono h)

theorem sum_int {ι : Type*} [Fintype ι] (F : ι → Density n) (h : ∀ i, Continuous (F i)) :
    (∑ i, ∫ x, F i x ∂μ n) = ∫ x, ∑ i, F i x ∂μ n :=
  (integral_finsetSum _ (fun i _ => int (h i))).symm

theorem int_coord (i : Fin n) {F : ℝ → ℝ} (h : Continuous F) :
    (∫ x, F (x i) ∂μ n) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, F t := by
  rw [μ, integral_comp_eval h.aestronglyMeasurable, marginal, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  simp

theorem coord_mean (i : Fin n) : (∫ x, x i ∂μ n) = 0 := by
  rw [int_coord i (F := fun t => t) continuous_id, integral_id]
  norm_num

theorem W_mean (i : Fin n) : (∫ x, W x i ^ 2 ∂μ n) = 8 / 15 := by
  unfold W
  rw [int_coord i (F := fun t => (1 - t ^ 2)^2) (by fun_prop)]
  have hp : (fun t : ℝ => (1 - t ^ 2)^2) = (fun t => 1 - 2 * t ^ 2 + t ^ 4) := by
    ext t; ring
  rw [hp, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  · norm_num
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem bounds {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    |x i| ≤ 1 ∧ 0 ≤ W x i ∧ W x i ≤ 1 := by
  have ha : |x i| ≤ 1 := abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  exact ⟨ha, sub_nonneg.mpr (by nlinarith [(abs_le.mp ha).1, (abs_le.mp ha).2]), sub_le_self _ (sq_nonneg _)⟩

@[fun_prop] theorem cont_W (i : Fin n) : Continuous (fun x => W x i) := by
  unfold W; fun_prop
@[fun_prop] theorem cont_len : Continuous (len (n := n)) := by
  unfold len sqNorm; fun_prop

theorem len_nn (v : Space n) : 0 ≤ len v := Real.sqrt_nonneg _
theorem len_sq (v : Space n) : len v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem le_len (v : Space n) (i : Fin n) : |v i| ≤ len v := by
  rw [← sq_le_sq₀ (abs_nonneg _) (len_nn _), sq_abs, len_sq]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem len_mono {v w : Space n} (h : ∀ i, |v i| ≤ |w i|) : len v ≤ len w :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i))

theorem len_norm (v : Space n) : len v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [← sq_eq_sq₀ (len_nn _) (norm_nonneg _), len_sq, EuclideanSpace.real_norm_sq_eq]

theorem len_add (v w : Space n) : len (fun i => v i + w i) ≤ len v + len w := by
  simp only [len_norm]
  exact norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem len_sub (v w : Space n) : len (fun i => v i - w i) ≤ len v + len w := by
  simp only [len_norm]
  exact norm_sub_le (WithLp.toLp 2 v) (WithLp.toLp 2 w)

theorem len_mul (c : ℝ) (v : Space n) : len (fun i => c * v i) = |c| * len v := by
  rw [← sq_eq_sq₀ (len_nn _) (mul_nonneg (abs_nonneg _) (len_nn _)), mul_pow,
    sq_abs, len_sq, len_sq, Finset.mul_sum]
  simp only [mul_pow]

theorem len_sum (v : Space n) : len v ≤ ∑ i, |v i| := by
  by_cases hv : len v = 0
  · rw [hv]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (len_nn _) (Ne.symm hv))
  rw [← sq, len_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa [← sq] using mul_le_mul_of_nonneg_right (le_len v i) (abs_nonneg (v i))

theorem cs (v w : Space n) : |∑ i, v i * w i| ≤ len v * len w := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [abs_mul, len, sqNorm] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |v i|) (fun i => |w i|)

end Face
end CubeLocal
