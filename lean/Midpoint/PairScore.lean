-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.WeightRatio

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def normalDiff (x y : Space n) : Space n := fun i => ratio (x i) (y i)

def pairScore (p : Space n × Space n) := score (normalDiff p.1 p.2)

theorem normalDiff_mem {x y : Space n} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    normalDiff x y ∈ cube n :=
  cube_mem.mpr (fun i => ratio_le (cube_mem.mp hx i) (cube_mem.mp hy i))

theorem pairScore_meas : Measurable (pairScore (n := n)) := by
  unfold pairScore
  apply score_cont.measurable.comp (f := fun p : Space n × Space n => normalDiff p.1 p.2)
  unfold normalDiff ratio
  fun_prop

theorem pairScore_symm (p : Space n × Space n) : pairScore p.swap = pairScore p := by
  have h : normalDiff p.2 p.1 = -normalDiff p.1 p.2 := by
    ext i
    simp [normalDiff,ratio,add_comm (p.2 i),← neg_div,neg_sub]
  simp [pairScore,h,score,sqNorm]

theorem normalDiff_inverse {s : Space n} (hs : ∀ i, |s i| < 1) (z : Space n) :
    normalDiff (s+offset s z) (s-offset s z) = z := by
  ext i
  have hp : 1-|s i| ≠ 0 := (sub_pos.mpr (hs i)).ne'
  simp only [normalDiff,ratio,Pi.add_apply,Pi.sub_apply,offset]
  rw [show s i+(1-|s i|)*z i + (s i-(1-|s i|)*z i) = 2*s i by ring,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_one_sub]
  field_simp
  ring

theorem cube_pair_ae : ∀ᵐ p ∂(Face.μ n).prod (Face.μ n), p.1 ∈ cube n ∧ p.2 ∈ cube n := by
  have h₁ : MeasurePreserving Prod.fst ((Face.μ n).prod (Face.μ n)) (Face.μ n) :=
    measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd ((Face.μ n).prod (Face.μ n)) (Face.μ n) :=
    measurePreserving_snd
  exact (h₁.quasiMeasurePreserving.ae (Face.ae_cube n)).and
    (h₂.quasiMeasurePreserving.ae (Face.ae_cube n))

theorem pairScore_int : Integrable pairScore ((Face.μ n).prod (Face.μ n)) := by
  apply Integrable.of_bound pairScore_meas.aestronglyMeasurable (4*(n+1:ℝ))
  filter_upwards [cube_pair_ae] with p hp
  exact score_bound (normalDiff_mem hp.1 hp.2)

theorem ratio_marginal {x : ℝ} (hx : |x| < 1) :
    3 * x^2 - W x = 3 * ∫ y, (ratio x y)^2 ∂Face.marginal := by
  rw [weight_ratio hx, Face.marginal,integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat,smul_eq_mul]
  ring

theorem pairScore_avg {x : Space n} (hx : x ∈ interior (cube n)) :
    (∫ y, pairScore (x,y) ∂Face.μ n) = score x - ∑ i, W (x i) := by
  have hi (i : Fin n) : Integrable (fun y : Space n => (ratio (x i) (y i))^2) (Face.μ n) := by
    apply Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold ratio; fun_prop) 1
    filter_upwards [Face.ae_cube n] with y hy
    rw [Real.norm_eq_abs,abs_pow]
    simpa using pow_le_pow_left₀ (abs_nonneg _) (ratio_le
      (cube_mem.mp (interior_subset hx) i) (cube_mem.mp hy i)) 2
  have he (i : Fin n) : 3 * (∫ y : Space n, (ratio (x i) (y i))^2 ∂Face.μ n) =
      3*(x i)^2-W (x i) := by
    rw [ratio_marginal (interior_cube_strict hx i)]
    exact congrArg (fun r : ℝ => 3 * r)
      (transfer (measurePreserving_eval (fun _ => Face.marginal) i)
        (f := fun u => (ratio (x i) u)^2) (by unfold ratio; fun_prop))
  simp only [pairScore,score,sqNorm,normalDiff]
  rw [integral_sub ((integrable_finsetSum _ (fun i _ => hi i)).const_mul 3)
    (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem complement_cube (K : Set (Space n)) :
    (cube n \ K : Set (Space n)) =ᵐ[Face.μ n] Kᶜ := by
  filter_upwards [Face.ae_cube n] with x hx
  simp [hx]

theorem score_hole (K : Set (Space n)) :
    (∫ p in Kᶜ ×ˢ univ, pairScore p ∂(Face.μ n).prod (Face.μ n)) = firstOrder K - M K := by
  have hi : Integrable (fun x : Space n => ∑ i, W (x i)) (Face.μ n) :=
    Face.int (continuous_finsetSum _ (fun i _ => weight_continuous.comp (continuous_apply i)))
  rw [setIntegral_prod _ pairScore_int.integrableOn,firstOrder,M,uniform_cube_eq,
    Measure.restrict_congr_set (complement_cube K),
    ← integral_sub (Face.int score_cont).restrict hi.restrict]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Face.ae_open_cube n)] with x hx
  rw [setIntegral_univ]
  exact pairScore_avg (mem_interior_iff_mem_nhds.mpr hx)

end Midpoint
