-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairScore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def failedScore (K : Set (Space n)) : Space n × Space n → ℝ :=
  (K ×ˢ K)ᶜ.indicator pairScore

theorem failedScore_meas (hK : Body K) : Measurable (failedScore K) :=
  pairScore_meas.indicator (hK.compact.measurableSet.prod hK.compact.measurableSet).compl

theorem failedScore_int (hK : Body K) :
    Integrable (failedScore K) ((Face.μ n).prod (Face.μ n)) :=
  pairScore_int.indicator (hK.compact.measurableSet.prod hK.compact.measurableSet).compl

/-- The term counted twice is supported on a product of two copies of the hole. -/
theorem score_union (hK : Body K) (hq : K ⊆ cube n) :
    |(∫ p, failedScore K p ∂(Face.μ n).prod (Face.μ n)) - 2*(firstOrder K - M K)| ≤
      4*(n+1:ℝ)*loss K^2 := by
  let μ := Face.μ n
  have hm := hK.compact.measurableSet.compl
  have hi : Integrable pairScore (μ.prod μ) := pairScore_int
  have he : failedScore K = fun p =>
      (Kᶜ ×ˢ univ).indicator pairScore p + (univ ×ˢ Kᶜ).indicator pairScore p -
        (Kᶜ ×ˢ Kᶜ).indicator pairScore p := by
    ext p
    by_cases h : p.1 ∈ K <;> by_cases h' : p.2 ∈ K <;>
      simp [failedScore,indicator,h,h']
  have hswap : (∫ p in univ ×ˢ Kᶜ, pairScore p ∂μ.prod μ) = firstOrder K - M K := by
    have h := setIntegral_prod_swap (μ := μ) (ν := μ) Kᶜ univ pairScore
    simp_rw [pairScore_symm] at h
    exact h.trans (score_hole K)
  have hboth : |∫ p in Kᶜ ×ˢ Kᶜ, pairScore p ∂μ.prod μ| ≤ 4*(n+1:ℝ)*loss K^2 := by
    have h := norm_integral_le_of_norm_le_const
      (μ := (μ.prod μ).restrict (Kᶜ ×ˢ Kᶜ)) (f := pairScore) (C := 4*(n+1:ℝ)) (by
        filter_upwards [ae_restrict_of_ae (cube_pair_ae (n := n))] with p hp
        exact score_bound (normalDiff_mem hp.1 hp.2))
    have hn : μ.real Kᶜ = loss K := by
      rw [measureReal_compl hK.compact.measurableSet,probReal_univ,mass_loss hK hq,sub_sub_cancel]
    rw [Real.norm_eq_abs,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
    rw [← hn,sq,← measureReal_prod_prod]
    exact h
  unfold μ at *
  rw [he]
  dsimp only
  rw [integral_sub (f := fun p => (Kᶜ ×ˢ univ).indicator pairScore p + (univ ×ˢ Kᶜ).indicator pairScore p)
    ((hi.indicator (hm.prod MeasurableSet.univ)).add
    (hi.indicator (MeasurableSet.univ.prod hm))) (hi.indicator (hm.prod hm)),
    integral_add (hi.indicator (hm.prod MeasurableSet.univ)) (hi.indicator (MeasurableSet.univ.prod hm)),
    integral_indicator (hm.prod MeasurableSet.univ),integral_indicator (MeasurableSet.univ.prod hm),
    integral_indicator (hm.prod hm),hswap,score_hole]
  rw [show ∀ a b : ℝ, a+a-b-2*a = -b by intros; ring,abs_neg]
  exact hboth

def fiberScore (K : Set (Space n)) (s : Space n) :=
  firstOrder (cube n ∩ fiber K s)

theorem fiberScore_eq (hK : Body K) {s : Space n} (hs : ∀ i, |s i| < 1) :
    fiberScore K s = ∫ z, failedScore K (cubePair (s,z)) ∂Face.μ n := by
  rw [fiberScore,firstOrder,← integral_indicator ((cube_body n).compact.measurableSet.diff
    ((cube_body n).compact.measurableSet.inter (fiber_meas hK s)))]
  apply integral_congr_ae
  filter_upwards [Face.ae_cube n] with z hz
  have he : pairScore (cubePair (s,z)) = score z := congrArg score (normalDiff_inverse hs z)
  by_cases h : cubePair (s,z) ∈ K ×ˢ K
  · rw [indicator_of_notMem (show z ∉ cube n \ (cube n ∩ fiber K s)
      from fun hh => hh.2 ⟨hz,h⟩),failedScore,indicator_of_notMem (notMem_compl_iff.mpr h)]
  · rw [indicator_of_mem (show z ∈ cube n \ (cube n ∩ fiber K s)
      from ⟨hz,fun hh => h hh.2⟩),failedScore,indicator_of_mem (mem_compl h),he]

theorem fiberScore_avg (hK : Body K) :
    Integrable (fiberScore K) (centers n) ∧
    (∫ s, fiberScore K s ∂centers n) = ∫ p, failedScore K p ∂(Face.μ n).prod (Face.μ n) := by
  have hp := cubePair_preserving n
  have hi := (hp.integrable_comp (failedScore_meas hK).aestronglyMeasurable).2
    (failedScore_int hK)
  have he : fiberScore K =ᵐ[centers n] fun s => ∫ z, (failedScore K ∘ cubePair) (s,z) ∂Face.μ n :=
    center_ae.mono fun _ hs => fiberScore_eq hK hs
  exact ⟨hi.integral_prod_left.congr he.symm,
    (integral_congr_ae he).trans ((integral_prod _ hi).symm.trans
      (transfer hp (failedScore_meas hK)))⟩

end Midpoint
