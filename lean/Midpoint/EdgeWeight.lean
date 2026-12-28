-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LensLoss

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {s : Space n}

def edgeWeight (s : Space n) := ∏ i, (1-|s i|) ^ (-3/4:ℝ)

theorem edge_integrable : IntegrableOn (fun x : ℝ => (1-|x|)^(-3/4:ℝ)) (Icc (-1) 1) := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := (0:ℝ)) (b := 1)
    (by norm_num : (-1:ℝ) < -3/4)
  have hl : IntervalIntegrable (fun x : ℝ => (1+x)^(-3/4:ℝ)) volume (-1) 0 := by
    simpa using h.comp_add_left 1
  have hr : IntervalIntegrable (fun x : ℝ => (1-x)^(-3/4:ℝ)) volume 0 1 := by
    simpa using (h.comp_sub_left 1).symm
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
  refine IntervalIntegrable.trans (b := 0) ?_ ?_
  · refine (intervalIntegrable_congr ?_).mp hl
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    intro x hx
    simp [abs_of_nonpos hx.2]
  · refine (intervalIntegrable_congr ?_).mp hr
    rw [uIoc_of_le zero_le_one]
    intro x hx
    simp [abs_of_pos hx.1]

theorem edgeWeight_int (n : ℕ) : IntegrableOn edgeWeight (cube n) := by
  rw [IntegrableOn,cube,← pi_univ_Icc,volume_pi,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin n) (x : ℝ) => (1-|x|)^(-3/4:ℝ))
    (fun _ => edge_integrable)

theorem edgeWeight_eq (hs : ∀ i, |s i| < 1) :
    edgeWeight s = radiusProduct s ^ (-3/4:ℝ) := by
  unfold edgeWeight radiusProduct
  suffices ∀ S : Finset (Fin n), (∏ i ∈ S, (1-|s i|)^(-3/4:ℝ)) =
      (∏ i ∈ S, (1-|s i|))^(-3/4:ℝ) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,Real.mul_rpow
      (sub_nonneg.mpr (hs i).le) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hs j).le)]

theorem rejected_majorant (hK : Body K) (hq : K ⊆ cube n) (hs : ∀ i, |s i| < 1) :
    (centerWeight s).toReal * rejected K s ^ 2 ≤
      (2 * loss K) ^ (7/4:ℝ) * edgeWeight s := by
  have he : (centerWeight s).toReal = radiusProduct s := by
    rw [centerWeight,ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (sub_nonneg.mpr (hs i).le)
  obtain ⟨h₀,h₁⟩ := rejected_range K s
  have hr := radiusProduct_pos hs
  have hp := loss_nonneg hq
  rw [he,edgeWeight_eq hs]
  calc
    _ ≤ radiusProduct s * rejected K s ^ (7/4:ℝ) := by
      rw [← Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' h₀ h₁
        (by norm_num) (by norm_num)) hr.le
    _ = (radiusProduct s * rejected K s) ^ (7/4:ℝ) * radiusProduct s ^ (-3/4:ℝ) := by
      rw [Real.mul_rpow hr.le h₀,mul_right_comm,← Real.rpow_add hr,
        show (7/4:ℝ)+ -3/4 = 1 by norm_num,Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (rejected_density_le hK hq hs) (by norm_num)) (by positivity)

theorem centerWeight_off {s : Space n} (hs : s ∉ cube n) : centerWeight s = 0 := by
  rw [cube_mem] at hs
  push Not at hs
  obtain ⟨i,hi⟩ := hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hi.le))

theorem rejected_second_bound (hK : Body K) (hq : K ⊆ cube n) :
    rejectedSecond K ≤ (2*loss K)^(7/4:ℝ) * ∫ s in cube n, edgeWeight s := by
  have hm : Measurable (centerWeight (n := n)) := by unfold centerWeight; fun_prop
  have ht : ∀ᵐ s : Space n ∂volume, centerWeight s < ∞ :=
    ae_of_all _ fun _ => ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)
  rw [rejectedSecond,centers_density,integral_withDensity_eq_integral_toReal_smul hm ht,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube n)
      (by intro x hx; simp [centerWeight_off hx]),← integral_const_mul]
  have hi := rejected_sq_int hK
  rw [centers_density,integrable_withDensity_iff_integrable_smul' hm ht] at hi
  apply integral_mono_ae hi.restrict ((edgeWeight_int n).const_mul _)
  have ha := uniform_interior (cube_body n)
  rw [uniform_restrict (cube_body n),Measure.ae_ennreal_smul_measure_iff
    (ENNReal.inv_ne_zero.mpr (cube_body n).compact.measure_lt_top.ne)] at ha
  filter_upwards [ha] with s hs
  exact rejected_majorant hK hq (interior_cube_strict hs)

/-- A power remainder sufficient for both limits of Theorem 2.1. -/
theorem fixed_expansion (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Space n), Body K → K ⊆ cube n →
      |(1-loss K)^2 * deficit K - 2*M K| ≤ C * (loss K)^(7/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := scaled_expansion hn
  let E := ∫ s in cube n, edgeWeight s
  refine ⟨C * (1 + 2^(7/4:ℝ)*|E|),by positivity,?_⟩
  intro K hK hq
  have hp := loss_nonneg hq
  have h₁ : loss K ^ 2 ≤ (loss K)^(7/4:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hp (loss_lt_one hK).le (by norm_num) (by norm_num)
  have h₂ : rejectedSecond K ≤ (2*loss K)^(7/4:ℝ) * |E| :=
    (rejected_second_bound hK hq).trans
      (mul_le_mul_of_nonneg_left (le_abs_self E) (by positivity))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp] at h₂
  exact (h K hK hq).trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    hC.le).trans_eq (by ring))

end Midpoint
