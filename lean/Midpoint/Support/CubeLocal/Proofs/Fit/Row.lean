-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Center
public import Midpoint.Support.CubeLocal.Proofs.Fit.Move

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open Face
open scoped NNReal

theorem core_eq (m : ℕ) (u : ℝ) : core m u =
    Icc (fun _ => -(1-u)) (fun _ => 1-u) := by
  ext z
  simp [core, Pi.le_def, abs_le, forall_and]

theorem strip (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (μ m).real (core m u)ᶜ ≤ m * u := by
  have hm : MeasurableSet (core m u) := by rw [core_eq]; exact measurableSet_Icc
  have hsub : core m u ⊆ cube m := by
    intro x hx
    have h (i : Fin m) : |x i| ≤ 1 := le_trans (hx i) (by linarith)
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have hvol : (μ m).real (core m u) = (1 - u)^m := by
    rw [μ_eq, Measure.real, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm,
      inter_eq_left.mpr hsub, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      core_eq, Real.volume_Icc_pi_toReal (by intro i; dsimp; linarith)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_ofNat,
      ← mul_pow]
    congr 1
    ring
  rw [measureReal_compl hm, hvol, probReal_univ]
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ -u) m
  rw [← sub_eq_add_neg] at hh
  linarith

theorem mean_bound {g : Density m} {u a b : ℝ} (hi : Integrable g (μ m))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ z ∂μ m, g z ≤ b ∧ (z ∈ core m u → g z ≤ a)) :
    mean g ≤ a + b * (m * u) := by
  have hm : MeasurableSet (core m u)ᶜ := by rw [core_eq]; exact measurableSet_Icc.compl
  let F : Density m := (core m u)ᶜ.indicator (fun _ => b)
  have hF : Integrable F (μ m) := (integrable_const b).indicator hm
  have hg : g ≤ᵐ[μ m] (fun x => a + F x) := by
    filter_upwards [h] with z hz
    by_cases hx : z ∈ core m u
    · simpa [F, hx] using hz.2 hx
    · simp only [F, indicator_of_mem (show z ∈ (core m u)ᶜ from hx)]
      exact hz.1.trans (le_add_of_nonneg_left ha)
  have hh := integral_mono_ae hi (show Integrable (fun z => a + F z) (μ m) from
    (integrable_const _).add hF) hg
  rw [integral_add (integrable_const _) hF, integral_const, probReal_univ, one_smul] at hh
  unfold F at hh
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm _ b] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (strip m hu hu') hb))

theorem grad_int {k : ℝ≥0} {g : Density m} (hg : LipschitzWith k g) (j : Fin m) :
    Integrable (fun z => W z j ^ 2 * grad g z j) (μ m) := by
  rw [μ_eq]
  apply Integrable.smul_measure _ (by finiteness)
  apply (weighted_int hg j).congr
  filter_upwards [ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))] with z hz
  rw [hz.lineDeriv_eq_fderiv]
  rfl

theorem slope_sum {k : ℝ≥0} {g : Density m} (hg : LipschitzWith k g) :
    ∑ j, |slope g j| ≤ 15 / 8 * mean (weightedSum g) := by
  unfold weightedSum mean
  rw [integral_finsetSum _ (fun i _ => (grad_int hg i).abs), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [slope_eq_beta hg, β, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 15 / 8)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := μ m) (fun z => W z j ^ 2 * grad g z j)

theorem row_bound {S : Set (Space (m+1))} (hk : Body S) (ht : 0 ≤ t)
    (hu : t ≤ radius (m+1)) (h : sandwiched S t) {B : Mat (m+1)}
    (hb : smallRows t B) : smallRows t (update S B) := by
  intro i
  let g := remainder S B i
  obtain ⟨k, hg⟩ := rem_lipschitz hk ht h B i
  have hc := rem_convex hk ht h B i
  have hu₀ : 0 ≤ 128*t := by positivity
  have hu₁ : 128*t ≤ 1 := by linarith [(radius_bound hu).2]
  have hm : 0 ≤ mean g :=
    integral_nonneg_of_ae ((ae_cube m).mono fun z hz => (remainder_bounds ht hu h hb i hz).1)
  have hsmall : ∀ z ∈ cube m, z ∈ core m (128*t) → g z ≤ 2*t := by
    intro z hz hz'
    exact remainder_inner ht hu h hb i hz (fun j => (hz' j).trans (by linarith))
  have hmean : mean g ≤ 2*t + 66*t*(m*(128*t)) := by
    apply mean_bound (int hg.continuous) hu₀ hu₁ (by positivity) (by positivity)
    exact (ae_cube m).mono fun z hz => ⟨(remainder_bounds ht hu h hb i hz).2, hsmall z hz⟩
  have hwi : Integrable (weightedSum g) (μ m) :=
    integrable_finsetSum _ fun j _ => (grad_int hg j).abs
  have hw : mean (weightedSum g) ≤ 8*t + 264*t*(m*(128*t)) := by
    refine mean_bound hwi hu₀ hu₁ (by positivity) (by positivity) ?_
    have hae : ∀ᵐ z ∂μ m, DifferentiableAt ℝ g z := by
      rw [μ_eq]
      exact (ae_restrict_of_ae (hg.ae_differentiableAt (μ := volume))).filter_mono
        (Measure.ae_smul_measure_le _)
    filter_upwards [hae, ae_cube m] with z hd hz
    have hmove : weightedSum g z ≤ 4 * (g (z + move g z) - g z) := move_bound hc hz hd
    have hz' := moved_cube g hz
    have hl : 0 ≤ g z := (remainder_bounds ht hu h hb i hz).1
    constructor
    · have hh : g (z + move g z) ≤ 66*t := (remainder_bounds ht hu h hb i hz').2
      linarith
    · intro hx
      have hh : g (z + move g z) ≤ 2*t := remainder_inner ht hu h hb i hz' (moved_core g hz hx)
      linarith
  have hs : ∑ j, |slope g j| ≤ 15/8 * mean (weightedSum g) := slope_sum hg
  rw [Fin.sum_univ_succAbove _ i]
  simp only [update, Matrix.of_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    abs_neg]
  change |mean g| + ∑ j, |slope g j| ≤ 32 * t
  rw [abs_of_nonneg hm]
  have hz : m * t ≤ 1 / 1000000 := by linarith [(radius_bound hu).1]
  nlinarith [mul_le_mul_of_nonneg_right hz ht]

end Fit
end CubeLocal
