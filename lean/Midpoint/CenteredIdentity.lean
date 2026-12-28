-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CenteredPair
public import Midpoint.CornerScore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem score_zero_mean (n : ℕ) : (∫ z, score z ∂Face.μ n) = -2 := by
  have he : score (n := n) = fun x => (∑ i, momentTerm (x i)) - 2 := by
    ext x
    simp [score,momentTerm,sqNorm,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hi (i : Fin n) : Integrable (fun x => momentTerm (x i)) (Face.μ n) :=
    Face.int (momentTerm_cont.comp (continuous_apply i))
  rw [he,integral_sub (integrable_finsetSum _ fun i _ => hi i) (integrable_const _),
    integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul]
  simp_rw [eval_integral _ momentTerm_cont.measurable,momentTerm_avg]
  simp

theorem pairScore_mean (n : ℕ) :
    (∫ z, pairScore z ∂(Face.μ n).prod (Face.μ n)) = -2 := by
  have h := cubePair_preserving n
  have hi := (h.integrable_comp pairScore_meas.aestronglyMeasurable).mpr pairScore_int
  rw [← transfer h pairScore_meas]
  refine (integral_prod _ hi).trans ?_
  have he : (fun s => ∫ z, (pairScore ∘ cubePair) (s,z) ∂Face.μ n) =ᵐ[centers n]
      fun _ => (-2:ℝ) := by
    filter_upwards [center_ae] with s hs
    rw [← score_zero_mean n]
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg score (normalDiff_inverse hs z)
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem centered_failure (hK : Body K) (hq : K ⊆ cube n) :
    (∫ z, failedScore K z ∂(Face.μ n).prod (Face.μ n)) =
      2*(1-loss K)*(firstOrder K - M K) -
        (∫ z, centeredScore Kᶜ z ∂(Face.μ n).prod (Face.μ n)) - 2*loss K^2 := by
  have hm := hK.compact.measurableSet.compl
  have hi : Integrable pairScore ((Face.μ n).prod (Face.μ n)) := pairScore_int
  have hmass : (Face.μ n).real Kᶜ = loss K := by
    rw [measureReal_compl hK.compact.measurableSet,probReal_univ,mass_loss hK hq,sub_sub_cancel]
  let B := (Kᶜ ×ˢ (univ : Set (Space n))).indicator pairScore
  let C := ((univ : Set (Space n)) ×ˢ Kᶜ).indicator pairScore
  have hb : Integrable B ((Face.μ n).prod (Face.μ n)) := hi.indicator (hm.prod MeasurableSet.univ)
  have hc : Integrable C ((Face.μ n).prod (Face.μ n)) := hi.indicator (MeasurableSet.univ.prod hm)
  have he : failedScore K = fun z =>
      (1-loss K)*(B z + C z) - centeredScore Kᶜ z + loss K^2 * pairScore z := by
    ext z
    by_cases hx : z.1 ∈ K <;> by_cases hy : z.2 ∈ K <;>
      simp [failedScore,centeredScore,centeredEvent,B,C,indicator,hx,hy,hmass] <;> ring
  have hswap : (∫ z, C z ∂(Face.μ n).prod (Face.μ n)) = firstOrder K - M K := by
    have h := setIntegral_prod_swap (μ := Face.μ n) (ν := Face.μ n) Kᶜ univ pairScore
    simp_rw [pairScore_symm] at h
    exact (integral_indicator (MeasurableSet.univ.prod hm)).trans (h.trans (score_hole K))
  rw [he,integral_add (f := fun z => (1-loss K)*(B z + C z) - centeredScore Kᶜ z)
      (((hb.add hc).const_mul _).sub (centeredScore_int hm)) (hi.const_mul _),
    integral_sub (f := fun z => (1-loss K)*(B z + C z))
      ((hb.add hc).const_mul _) (centeredScore_int hm),
    integral_const_mul,integral_const_mul,integral_add hb hc,hswap,pairScore_mean]
  unfold B
  rw [integral_indicator (hm.prod MeasurableSet.univ),score_hole]
  ring

theorem fiberScore_empty (_hK : Body K) (s : Space n) (hs : R₂ K s = 0) :
    fiberScore K s = -2 := by
  have h₀ : Face.μ n (fiber K s) = 0 := by
    rw [← measureReal_eq_zero_iff, fiber_mass,hs]
  have he : cube n \ (cube n ∩ fiber K s) =ᵐ[Face.μ n] univ := by
    have ha : ∀ᵐ x ∂Face.μ n, x ∉ fiber K s := by simpa [ae_iff] using h₀
    filter_upwards [ha,Face.ae_cube n] with x hx hx'
    simp [hx,hx']
  rw [fiberScore,firstOrder,Measure.restrict_congr_set he,Measure.restrict_univ,score_zero_mean]

end Midpoint
