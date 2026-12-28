-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BiasTilt

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

theorem test_density {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A : Set α} (_hA : MeasurableSet A) (hp : 0 < μ.real A)
    {g : α → ℝ} (hi : Integrable g μ) (hn : ∀ x, 0 < g x)
    (hm : (∫ x, g x ∂μ) ≤ 1) (hl : Integrable (fun x => Real.log (g x)) μ) :
    (∫ x in A, Real.log (g x) ∂μ) ≤ μ.real A * Real.log (1/μ.real A) := by
  have hgA : IntegrableOn g A μ := hi.integrableOn
  have hlA : IntegrableOn (fun x => Real.log (g x)) A μ := hl.integrableOn
  have hc : IntegrableOn (fun _ : α => Real.log (μ.real A)) A μ :=
    integrable_const _
  have h1 : IntegrableOn (fun _ : α => (1 : ℝ)) A μ :=
    integrable_const _
  have hpoint (x : α) :
      Real.log (g x) + Real.log (μ.real A) ≤ g x * μ.real A - 1 := by
    rw [← Real.log_mul (ne_of_gt (hn x)) (ne_of_gt hp)]
    exact Real.log_le_sub_one_of_pos (mul_pos (hn x) hp)
  have hbound :
      (∫ x in A, Real.log (g x) + Real.log (μ.real A) ∂μ) ≤
        ∫ x in A, g x * μ.real A - 1 ∂μ :=
    integral_mono_ae (hlA.add hc) ((hgA.mul_const (μ.real A)).sub h1)
      (Filter.Eventually.of_forall hpoint)
  simp only [integral_add hlA hc,
    integral_sub (hgA.mul_const (μ.real A)) h1,
    integral_mul_const, setIntegral_const, smul_eq_mul, mul_one] at hbound
  have hmass : (∫ x in A, g x ∂μ) ≤ 1 :=
    (setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun x => (hn x).le)).trans hm
  have hmass' := mul_le_mul_of_nonneg_right hmass hp.le
  rw [one_div, Real.log_inv]
  nlinarith

theorem total_bias {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A)
    (hp : 0 < (Face.μ n).real A) :
    ∑ i, biasMass A i ^ 2 ≤ 16 * ((Face.μ n).real A)^2 * Real.log (1/(Face.μ n).real A) := by
  let f := fun (i : Fin n) (t : ℝ) => 1 + biasTilt A i t
  have hf (i : Fin n) (u : ℝ) : 0 < f i u := by
    unfold f
    linarith [(abs_le.mp (tilt_abs hA hp i u).2).1]
  have hi (i : Fin n) : Integrable (biasTilt A i) Face.marginal :=
    bound_int (tilt_meas hA i) (C := 1/2) fun _ => (tilt_abs hA hp i _).2
  have hj (i : Fin n) : Integrable (f i) Face.marginal :=
    (integrable_const _).add (hi i)
  let g := fun x : Space n => ∏ i, f i (x i)
  have hg : Integrable g (Face.μ n) := Integrable.fintype_prod (f := f) hj
  have hg₀ (x : Space n) : 0 < g x := Finset.prod_pos fun i _ => hf i _
  have h₁ (i : Fin n) : (∫ t, f i t ∂Face.marginal) = 1 := by
    unfold f
    rw [integral_add (integrable_const _) (hi i),tilt_average hA]
    simp
  have hm : (∫ x, g x ∂Face.μ n) = 1 := by
    unfold g
    rw [Face.μ,integral_fintype_prod_eq_prod f]
    simp [h₁]
  have he : (fun x => Real.log (g x)) = fun x => ∑ i, Real.log (1+biasTilt A i (x i)) :=
    funext fun x => Real.log_prod (fun i _ => (hf i (x i)).ne')
  have hl : Integrable (fun x => Real.log (g x)) (Face.μ n) := by
    rw [he]
    exact integrable_finsetSum _ (fun i _ => tilt_log_int hA hp i)
  have h := test_density hA hp hg hg₀ hm.le hl
  rw [he,integral_finsetSum _ (fun i _ => (tilt_log_int hA hp i).integrableOn)] at h
  have hs := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => tilt_log_lower hA hp i)).trans h
  rw [← Finset.sum_div,div_le_iff₀ (by positivity)] at hs
  linarith

end Midpoint
