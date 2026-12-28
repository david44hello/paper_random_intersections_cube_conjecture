-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PolyWeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {A : Set (Space n)}

def marginalChance (A : Set (Space n)) (i : Fin n) (t : ℝ) :=
  (Face.μ n).real {x | Function.update x i t ∈ A}

def bias (A : Set (Space n)) (i : Fin n) (t : ℝ) :=
  marginalChance A i t - (Face.μ n).real A

def biasMass (A : Set (Space n)) (i : Fin n) :=
  ∫ t, |bias A i t| ∂Face.marginal

theorem chance_meas (hA : MeasurableSet A) (i : Fin n) : Measurable (marginalChance A i) :=
  real_section (hA.preimage (show Measurable (fun p : ℝ × Space n => Function.update p.2 i p.1)
    from measurable_update'.comp measurable_swap))

theorem bias_meas (hA : MeasurableSet A) (i : Fin n) : Measurable (bias A i) :=
  (chance_meas hA i).sub measurable_const

theorem eval_integral (i : Fin n) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (x i) ∂Face.μ n) = ∫ t, f t ∂Face.marginal :=
  transfer (measurePreserving_eval (fun _ => Face.marginal) i) hf

theorem eval_on_set (hA : MeasurableSet A) (i : Fin n) {f : ℝ → ℝ}
    (hf : Measurable f) (hi : Integrable f Face.marginal) :
    (∫ x in A, f (x i) ∂Face.μ n) =
      ∫ t, marginalChance A i t * f t ∂Face.marginal := by
  have hp : MeasurePreserving (fun x : Space n => x i) (Face.μ n) Face.marginal :=
    measurePreserving_eval (fun _ => Face.marginal) i
  let g := A.indicator (fun x => f (x i))
  have hm : Measurable g := (hf.comp hp.measurable).indicator hA
  have hg : Integrable g (Face.μ n) :=
    ((hp.integrable_comp hf.aestronglyMeasurable).mpr hi).indicator hA
  have hr : MeasurePreserving (fun p : Space n × ℝ => Function.update p.1 i p.2)
      ((Face.μ n).prod Face.marginal) (Face.μ n) := refresh_preserving i
  have hgi := (hr.integrable_comp hm.aestronglyMeasurable).2 hg
  rw [← integral_indicator hA,← transfer hr hm]
  refine (integral_prod_symm _ hgi).trans ?_
  apply integral_congr_ae
  filter_upwards with t
  have he : (fun x => g (Function.update x i t)) =
      {x : Space n | Function.update x i t ∈ A}.indicator (fun _ => f t) := by
    ext x
    by_cases h : Function.update x i t ∈ A <;> simp [g,indicator,h]
  change (∫ x, g (Function.update x i t) ∂Face.μ n) = _
  rw [he,integral_indicator_const _ (show MeasurableSet {x : Space n | Function.update x i t ∈ A}
    from hA.preimage (by fun_prop))]
  rfl

theorem chance_mean (hA : MeasurableSet A) (i : Fin n) :
    (∫ t, marginalChance A i t ∂Face.marginal) = (Face.μ n).real A := by
  simpa using (eval_on_set hA i (f := fun _ => 1) measurable_const (integrable_const _)).symm

theorem chance_int (hA : MeasurableSet A) (i : Fin n) : Integrable (marginalChance A i) Face.marginal :=
  bound_int (chance_meas hA i) (C := 1) fun _ =>
    (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one

theorem bias_int (hA : MeasurableSet A) (i : Fin n) : Integrable (bias A i) Face.marginal :=
  (chance_int hA i).sub (integrable_const _)

theorem bias_bounds (hA : MeasurableSet A) (i : Fin n) :
    0 ≤ biasMass A i ∧ biasMass A i ≤ 2 * (Face.μ n).real A := by
  refine ⟨integral_nonneg fun _ => abs_nonneg _,?_⟩
  have h (t : ℝ) : |bias A i t| ≤ marginalChance A i t + (Face.μ n).real A := by
    rw [bias]
    simpa [abs_of_nonneg (show 0 ≤ marginalChance A i t from measureReal_nonneg),
      abs_of_nonneg (show 0 ≤ (Face.μ n).real A from measureReal_nonneg)] using
      abs_sub (marginalChance A i t) ((Face.μ n).real A)
  refine (integral_mono (bias_int hA i).abs ((chance_int hA i).add (integrable_const _)) h).trans_eq ?_
  rw [integral_add' (chance_int hA i) (integrable_const _),chance_mean hA,integral_const,
    probReal_univ,one_smul,two_mul]

end Midpoint
