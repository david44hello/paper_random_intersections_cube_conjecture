-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CoordinateBias

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {A : Set (Space n)}

def biasSign (A : Set (Space n)) (i : Fin n) (u : ℝ) : ℝ :=
  if 0 ≤ bias A i u then 1 else -1

def biasTilt (A : Set (Space n)) (i : Fin n) (u : ℝ) :=
  biasMass A i / (8 * (Face.μ n).real A) *
    (biasSign A i u - ∫ t, biasSign A i t ∂Face.marginal)

theorem sign_meas (hA : MeasurableSet A) (i : Fin n) : Measurable (biasSign A i) :=
  Measurable.ite (measurableSet_le measurable_const (bias_meas hA i))
    measurable_const measurable_const

theorem biasSign_abs (A : Set (Space n)) (i : Fin n) (u : ℝ) : |biasSign A i u| = 1 := by
  unfold biasSign
  split <;> norm_num

theorem biasSign_int (hA : MeasurableSet A) (i : Fin n) : Integrable (biasSign A i) Face.marginal :=
  bound_int (sign_meas hA i) fun x => (biasSign_abs A i x).le

theorem signed_bias (hA : MeasurableSet A) (i : Fin n) :
    (∫ x in A, biasSign A i (x i) ∂Face.μ n) -
      (Face.μ n).real A * (∫ t, biasSign A i t ∂Face.marginal) = biasMass A i := by
  have hg := biasSign_int hA i
  have hi : Integrable (fun t => marginalChance A i t * biasSign A i t) Face.marginal := by
    refine bound_int ((chance_meas hA i).mul (sign_meas hA i)) (C := 1) ?_
    intro t
    rw [abs_mul,biasSign_abs,mul_one,abs_of_nonneg
      (show 0 ≤ marginalChance A i t from measureReal_nonneg)]
    exact measureReal_le_one
  rw [eval_on_set hA i (sign_meas hA i) hg,← integral_const_mul,
    ← integral_sub hi (hg.const_mul _),biasMass]
  apply integral_congr_ae
  filter_upwards with t
  rw [← sub_mul]
  change bias A i t * biasSign A i t = |bias A i t|
  rw [biasSign]
  split
  next h => rw [abs_of_nonneg h,mul_one]
  next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

theorem tilt_meas (hA : MeasurableSet A) (i : Fin n) : Measurable (biasTilt A i) :=
  measurable_const.mul ((sign_meas hA i).sub measurable_const)

theorem tilt_abs (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) (i : Fin n) (t : ℝ) :
    |biasTilt A i t| ≤ biasMass A i / (4 * (Face.μ n).real A) ∧
    |biasTilt A i t| ≤ 1/2 := by
  have h : |∫ t, biasSign A i t ∂Face.marginal| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ := Face.marginal) (f := biasSign A i)
      (C := 1) (ae_of_all _ fun t => (biasSign_abs A i t).le)
  obtain ⟨hb,hb'⟩ := bias_bounds hA i
  refine ⟨?_,?_⟩
  all_goals
    rw [biasTilt,abs_mul,abs_of_nonneg (by positivity :
      0 ≤ biasMass A i / (8 * (Face.μ n).real A))]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (biasSign_abs A i t).le h)) (by positivity)) ?_
    field_simp
    linarith

theorem tilt_average (hA : MeasurableSet A) (i : Fin n) :
    (∫ t, biasTilt A i t ∂Face.marginal) = 0 := by
  unfold biasTilt
  rw [integral_const_mul,integral_sub (biasSign_int hA i) (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_self,mul_zero]

theorem tilt_on_set (hA : MeasurableSet A) (i : Fin n) :
    (∫ x in A, biasTilt A i (x i) ∂Face.μ n) =
      biasMass A i ^2 / (8*(Face.μ n).real A) := by
  have hp := measurePreserving_eval (fun _ : Fin n => Face.marginal) i
  have hi : Integrable (fun x : Space n => biasSign A i (x i)) (Face.μ n) :=
    (hp.integrable_comp (sign_meas hA i).aestronglyMeasurable).mpr (biasSign_int hA i)
  unfold biasTilt
  rw [integral_const_mul,integral_sub hi.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,signed_bias hA i]
  ring

theorem log_one_lower {x : ℝ} (h : |x| ≤ 1/2) :
    x - x^2 ≤ Real.log (1+x) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp : 0 < 1+x := by linarith
  rcases le_total x 0 with h | h
  · apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(1+x))).mp
    nlinarith [log_small_quadratic hp (by linarith),mul_nonneg (sq_nonneg x)
      (show 0 ≤ 1+2*x by linarith)]
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv,← one_div] at hh
  have hg := (le_div_iff₀ hp).mp (show 1-Real.log (1+x) ≤ 1/(1+x) by linarith)
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith [mul_nonneg (sq_nonneg x) h]

theorem tilt_log_int (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) (i : Fin n) :
    Integrable (fun x : Space n => Real.log (1 + biasTilt A i (x i))) (Face.μ n) := by
  have hm := tilt_meas hA i
  refine bound_int ((measurable_const.add (hm.comp (measurable_pi_apply i))).log) (C := 2) ?_
  intro x
  have h := (tilt_abs hA hp i (x i)).2
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hu := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+biasTilt A i (x i))
  exact abs_le.mpr ⟨by nlinarith [log_one_lower h],by linarith⟩

theorem tilt_log_lower (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) (i : Fin n) :
    biasMass A i ^2 / (16 * (Face.μ n).real A) ≤
      ∫ x in A, Real.log (1 + biasTilt A i (x i)) ∂Face.μ n := by
  let c := biasMass A i / (4 * (Face.μ n).real A)
  have hm := tilt_meas hA i
  have hi : Integrable (fun x : Space n => biasTilt A i (x i)) (Face.μ n) :=
    bound_int (hm.comp (measurable_pi_apply i)) (C := 1/2) fun x => (tilt_abs hA hp i _).2
  have h : (∫ x in A, biasTilt A i (x i) - c^2 ∂Face.μ n) ≤
      ∫ x in A, Real.log (1+biasTilt A i (x i)) ∂Face.μ n := by
    refine integral_mono (hi.integrableOn.sub (integrable_const _)) (tilt_log_int hA hp i).integrableOn ?_
    intro x
    obtain ⟨h₁,h₂⟩ := tilt_abs hA hp i (x i)
    refine le_trans ?_ (log_one_lower h₂)
    have hh : (biasTilt A i (x i))^2 ≤ c^2 := by
      rw [← sq_abs (biasTilt A i (x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) h₁ _
    exact sub_le_sub_left hh _
  rw [integral_sub hi.integrableOn (integrable_const _),tilt_on_set hA i,
    setIntegral_const,smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold c
  field_simp
  ring

end Midpoint
