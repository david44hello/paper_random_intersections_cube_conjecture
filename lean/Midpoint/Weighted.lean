-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FailedScore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def rejected (K : Set (Space n)) (s : Space n) := 1 - R₂ K s

theorem rejected_range (K : Set (Space n)) (s : Space n) : rejected K s ∈ Icc (0:ℝ) 1 := by
  rw [rejected,← fiber_mass]
  exact ⟨sub_nonneg.mpr measureReal_le_one,sub_le_self _ measureReal_nonneg⟩

theorem rejected_meas (hK : Body K) : Measurable (rejected K) := by
  unfold rejected
  rw [R₂_accept]
  exact measurable_const.sub (accept_meas hK hK)

theorem rejected_sq_int (hK : Body K) :
    Integrable (fun s => (rejected K s)^2) (centers n) := by
  apply bound_int ((rejected_meas hK).pow_const 2) (C := 1)
  intro s
  obtain ⟨h₀,h₁⟩ := rejected_range K s
  rw [abs_pow,abs_of_nonneg h₀]
  simpa using pow_le_pow_left₀ h₀ h₁ 2

theorem rejected_eq (hK : Body K) (s : Space n) :
    rejected K s = loss (cube n ∩ fiber K s) := by
  rw [rejected,← fiber_mass,cube_measureReal (fiber_meas hK s),loss]

def weightedG (K : Set (Space n)) (s : Space n) := R₂ K s * G (lens K s)

theorem fiber_density_meas (hK : Body K) :
    Measurable fun s => (Face.μ n) (fiber K s) :=
  measurable_measure_prodMk_left ((hK.compact.measurableSet.prod
    hK.compact.measurableSet).preimage cubePair_cont.measurable)

theorem weightedG_avg (hn : 0 < n) (hK : Body K) (hq : K ⊆ cube n) :
    Integrable (weightedG K) (centers n) ∧
    (∫ s, weightedG K s ∂centers n) = (1-loss K)^2 * meanG K := by
  let f := fun s => (Face.μ n) (fiber K s)
  have hf : Measurable f := fiber_density_meas hK
  have ht : ∀ᵐ s ∂centers n, f s < ∞ := ae_of_all _ fun _ => measure_lt_top _ _
  have he : weightedG K = fun s => (f s).toReal • G (lens K s) := by
    ext s
    rw [weightedG,← fiber_mass]; rfl
  rw [he,← integrable_withDensity_iff_integrable_smul' hf ht,
    ← integral_withDensity_eq_integral_toReal_smul hf ht]
  unfold f
  rw [← midpoint_density hK hq,integral_smul_measure,ENNReal.toReal_pow]
  refine ⟨(lens_integrability hn (normalization n) (G_continuity n) K hK).smul_measure
    (by finiteness),?_⟩
  rw [← mass_loss hK hq]; rfl

theorem positive_fiber_ae (hK : Body K) (hq : K ⊆ cube n) :
    ∀ᵐ s ∂centers n, R₂ K s ≠ 0 → s ∈ interior K := by
  have h : ∀ᵐ s ∂((Face.μ n) K)^2 • midLaw K, s ∈ interior K :=
    (midLaw_interior hK).filter_mono (Measure.ae_smul_measure_le _)
  rw [midpoint_density hK hq,ae_withDensity_iff (fiber_density_meas hK)] at h
  filter_upwards [h] with s hs hr
  rw [← fiber_mass] at hr
  exact hs (fun hh => hr (by simp [Measure.real,hh]))

theorem fiberScore_bound (hK : Body K) (s : Space n) :
    |fiberScore K s| ≤ 4*(n+1:ℝ)*rejected K s := by
  have h : (Face.μ n).real (cube n \ (cube n ∩ fiber K s)) = rejected K s := by
    have hq : (Face.μ n).real (cube n) = 1 := by
      rw [cube_measureReal (cube_body n).compact.measurableSet,inter_self,cube_vol,
        div_self (by positivity)]
    rw [measureReal_sdiff inter_subset_left
      ((cube_body n).compact.measurableSet.inter (fiber_meas hK s)),hq,
      cube_measureReal ((cube_body n).compact.measurableSet.inter (fiber_meas hK s)),
      ← inter_assoc,inter_self,rejected_eq hK,loss]
  rw [fiberScore,firstOrder,← h]
  have hh := norm_integral_le_of_norm_le_const
    (μ := (Face.μ n).restrict (cube n \ (cube n ∩ fiber K s))) (f := score)
    (C := 4*(n+1:ℝ)) (by
      filter_upwards [ae_restrict_of_ae (Face.ae_cube n)] with x hx
      exact score_bound hx)
  simpa [Measure.real] using hh

theorem fiber_error (hK : Body K) (hq : K ⊆ cube n) {C : ℝ} (hC : 0 < C)
    (h : ∀ H : Set (Space n), Body H → H ⊆ cube n →
      |G H - firstOrder H| ≤ C * loss H ^ 2) :
    ∀ᵐ s ∂centers n, |weightedG K s - fiberScore K s| ≤
      (C + 4*(n+1:ℝ)) * rejected K s ^ 2 := by
  filter_upwards [positive_fiber_ae hK hq] with s hs
  have hb := fiberScore_bound hK s
  by_cases h₀ : R₂ K s = 0
  · rw [weightedG,h₀,zero_mul,zero_sub,abs_neg,rejected,h₀]
    rw [rejected,h₀] at hb
    linarith
  obtain ⟨hH,he⟩ := fiber_rescale hK hq (hs h₀)
  have hl := h _ hH inter_subset_left
  rw [← he,← rejected_eq hK] at hl
  change |G (lens K s) - fiberScore K s| ≤ _ at hl
  obtain ⟨hr,hr'⟩ := rejected_range K s
  have hw : weightedG K s - fiberScore K s =
      (1-rejected K s)*(G (lens K s)-fiberScore K s) - rejected K s * fiberScore K s := by
    rw [weightedG,rejected]; ring
  rw [hw]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg (sub_nonneg.mpr hr')]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hr)).trans hl)
    (mul_le_mul_of_nonneg_left hb hr)).trans_eq ?_
  ring

end Midpoint
