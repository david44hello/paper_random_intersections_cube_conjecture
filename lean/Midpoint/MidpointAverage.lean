-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ExpansionBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

/-- Conditional expectation of f at the first endpoint, at fixed midpoint. -/
def midpointAverage (f : Density n) (s : Space n) :=
  ∫ z, f (s+offset s z) ∂Face.μ n

def midpointNorm : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ A : Set (Space n), MeasurableSet A →
    (∫ s, midpointAverage (A.indicator 1) s ^ 2 ∂centers n) ≤
      (Face.μ n).real A ^ (4/3:ℝ) ∧
    (unconditional A → (∫ s, midpointAverage (A.indicator 1) s ^ 2 ∂centers n) ≤
      (Face.μ n).real A ^ (8/5:ℝ))

theorem cube_reflect (n : ℕ) : MeasurePreserving Neg.neg (Face.μ n) (Face.μ n) := by
  refine ⟨measurable_neg,?_⟩
  rw [Face.μ_eq,Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  have he : Neg.neg ⁻¹' cube n = cube n := by ext; simp [cube_mem]
  have h := Measure.restrict_map (μ := volume) measurable_neg (cube_body n).compact.measurableSet
  rw [Measure.map_neg_eq_self,he] at h
  exact h.symm

theorem midpoint_set {A : Set (Space n)} (hA : MeasurableSet A) (s : Space n) :
    midpointAverage (A.indicator 1) s = (Face.μ n).real {z | s+offset s z ∈ A} := by
  let p := fun z => s+offset s z
  have hm : Measurable p := by unfold p offset; fun_prop
  exact integral_indicator_one (hm hA)

theorem rejected_le_midpoint (hK : Body K) (s : Space n) :
    rejected K s ≤ 2 * midpointAverage (Kᶜ.indicator 1) s := by
  let A := {z : Space n | s+offset s z ∉ K}
  have hA : MeasurableSet A := hK.compact.measurableSet.compl.preimage
    (show Measurable (fun z => s+offset s z) by unfold offset; fun_prop)
  have he : (fiber K s)ᶜ = A ∪ Neg.neg ⁻¹' A := by
    ext z
    have hn : offset s (-z) = -offset s z := by ext; simp [offset]
    simp [fiber,cubePair,A,hn,sub_eq_add_neg]
    tauto
  rw [rejected,← fiber_mass,← probReal_univ (μ := Face.μ n),
    ← measureReal_compl (fiber_meas hK s),he,midpoint_set hK.compact.measurableSet.compl,two_mul]
  refine (measureReal_union_le _ _).trans_eq ?_
  rw [preimage_real (cube_reflect n) hA]
  rfl

theorem rejected_of_norm (h : midpointNorm) : RejectionPowers := by
  intro n hn K hK hq _ _
  have hm := hK.compact.measurableSet.compl
  have ha : Measurable (midpointAverage (Kᶜ.indicator 1)) := by
    have he := funext (midpoint_set hm)
    rw [he]
    exact real_section (hm.preimage
      (show Measurable (fun z : Space n × Space n => z.1 + offset z.1 z.2)
        by unfold offset; fun_prop))
  have hi : Integrable (fun s => midpointAverage (Kᶜ.indicator 1) s ^ 2) (centers n) := by
    refine bound_int (ha.pow_const 2) (C := 1) ?_
    intro s
    rw [midpoint_set hm,abs_pow,abs_of_nonneg measureReal_nonneg]
    exact le_trans (pow_le_pow_left₀ measureReal_nonneg measureReal_le_one 2) (by norm_num)
  have he : rejectedSecond K ≤ 4*∫ s, midpointAverage (Kᶜ.indicator 1) s ^ 2 ∂centers n := by
    rw [← integral_const_mul]
    apply integral_mono (rejected_sq_int hK) (hi.const_mul 4)
    intro s
    have hh := pow_le_pow_left₀ (rejected_range K s).1 (rejected_le_midpoint hK s) 2
    rw [mul_pow] at hh
    norm_num at hh
    exact hh
  have hb := h n hn Kᶜ hm
  rw [measureReal_compl hK.compact.measurableSet,probReal_univ,mass_loss hK hq,sub_sub_cancel] at hb
  refine ⟨he.trans (mul_le_mul_of_nonneg_left hb.1 (by norm_num)),fun hu => ?_⟩
  have hu' : unconditional Kᶜ := fun x hx y hy hy' =>
    hx (hu y hy' x fun i => (hy i).symm)
  exact he.trans (mul_le_mul_of_nonneg_left (hb.2 hu') (by norm_num))

theorem expansion_of_midpoint_norm {C : ℝ} (hC : 2 ≤ C) (hw : WeightedRemainder C)
    (h : midpointNorm) : Expansion := expansion_of_bounds hC hw (rejected_of_norm h)

end Midpoint
