-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {A : Set (Space n)}

theorem unit_indicator (hA : MeasurableSet A) : UnitTest (A.indicator (1 : Density n)) := by
  refine ⟨measurable_one.indicator hA, ?_, ?_⟩ <;> intro x <;> by_cases hx : x ∈ A <;> simp [hx]

theorem unit_average {f : Density n} (hf : UnitTest f) : UnitTest (midpointAverage f) := by
  have hm : Measurable (fun p : Space n × Space n => p.1 + offset p.1 p.2) := by
    unfold offset; fun_prop
  exact (hf.comp hm).avg

theorem reflect_marginal : MeasurePreserving Neg.neg Face.marginal Face.marginal := by
  refine ⟨measurable_neg, ?_⟩
  rw [Face.marginal, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  have he : Neg.neg ⁻¹' Icc (-1:ℝ) 1 = Icc (-1) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have h := Measure.restrict_map (μ := volume) measurable_neg
    (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
  rw [Measure.map_neg_eq_self,he] at h
  exact h.symm

theorem average_sign_test {f : Density n} (hm : Measurable f) (hu : SignTest f) :
    SignTest (midpointAverage f) := by
  intro x y h
  classical
  let σ (i : Fin n) (v : ℝ) := if y i = x i then v else -v
  have hp (i) : MeasurePreserving (σ i) Face.marginal Face.marginal := by
    by_cases hi : y i = x i
    · simp only [σ, ite_eq_left hi]
      exact ⟨measurable_id, Measure.map_id⟩
    · simp only [σ, ite_eq_right hi]
      exact reflect_marginal
  have hv : MeasurePreserving (fun v : Space n => fun i => σ i (v i)) (Face.μ n) (Face.μ n) := by
    refine ⟨Measurable.of_eval (fun i => (hp i).measurable.comp (measurable_pi_apply i)), ?_⟩
    rw [Face.μ,Measure.pi_map_pi (f := σ) (fun i => (hp i).measurable.aemeasurable)]
    simp_rw [fun i => (hp i).map_eq]
  rw [midpointAverage,midpointAverage, ← transfer (f := fun v => f (y + offset y v)) hv (hm.comp
    (show Measurable (fun v => y + offset y v) by unfold offset; fun_prop))]
  apply integral_congr_ae
  filter_upwards with v
  have he (i : Fin n) :
      |(y + offset y (fun j => σ j (v j))) i| = |(x + offset x v) i| := by
    simp only [Pi.add_apply,offset,σ,h i]
    rcases (abs_eq_abs.mp (h i)) with hh | hh
    · simp [hh]
    split
    · rename_i he; rw [he]
    · rw [hh,mul_neg,← neg_add,abs_neg]
  exact hu _ _ he

theorem average_sign (hA : MeasurableSet A) (hu : unconditional A) :
    SignTest (midpointAverage (A.indicator 1)) := by
  apply average_sign_test (unit_indicator hA).meas
  intro x y h
  have hi : y ∈ A ↔ x ∈ A :=
    ⟨fun hy => hu _ hy _ fun i => (h i).symm, fun hx => hu _ hx _ h⟩
  by_cases hx : x ∈ A
  · rw [indicator_of_mem (hi.mpr hx),indicator_of_mem hx]; rfl
  rw [indicator_of_notMem (mt hi.mp hx),indicator_of_notMem hx]

theorem mid_cubePair (p : Space n × Space n) : mid (cubePair p) = p.1 := by
  ext i
  simp [mid,cubePair]
  ring

theorem pair_mid_avg {f g : Density n} (hf : UnitTest f) (hg : UnitTest g) :
    (∫ z, f z.1 * g (mid z) ∂onPair n) =
    ∫ s, midpointAverage f s * g s ∂centers n := by
  have h := (hf.comp measurable_fst).mul (hg.comp mid_continuous.measurable)
  unfold onPair
  rw [← transfer (cubePair_preserving n) h.meas, integral_prod _
    (h.comp cubePair_cont.measurable).int]
  simp_rw [mid_cubePair, integral_mul_const]
  rfl

theorem pair_mid_square {g : Density n} (hg : UnitTest g) :
    (∫ z, g (mid z) ^ (2:ℝ) ∂onPair n) = ∫ s, g s ^ 2 ∂centers n := by
  simp_rw [Real.rpow_two]
  have h := (hg.comp mid_continuous.measurable).meas.pow_const (2:ℕ)
  unfold onPair
  rw [← transfer (f := fun z => g (mid z) ^ 2) (cubePair_preserving n) h]
  simp_rw [mid_cubePair]
  exact transfer measurePreserving_fst (hg.meas.pow_const _)

theorem pair_first_power (hA : MeasurableSet A) {q : ℝ} (hq : 0 < q) :
    (∫ z, (A.indicator (1 : Density n)) z.1 ^ q ∂onPair n) = (Face.μ n).real A := by
  have he (x) : (A.indicator (1 : Density n)) x ^ q = (A.indicator (1 : Density n)) x := by
    by_cases hx : x ∈ A <;> simp [hx,hq.ne']
  simp_rw [he]
  exact (transfer measurePreserving_fst (unit_indicator hA).meas).trans (integral_indicator_one hA)

end Midpoint
