-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {α : Type} [MeasurableSpace α]

theorem sublevel_limit (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (t q : ℝ) (h : ∀ r > t, q ≤ μ.real {x | f x ≤ r}) :
    q ≤ μ.real {x | f x ≤ t} := by
  let A := fun r => {x | f x ≤ r}
  have hm : Monotone A := fun _ _ h _ hx => le_trans hx h
  have he : (⋂ r > t, A r) = A t := by
    ext x
    simp only [mem_iInter,A,mem_ofPred_eq]
    refine ⟨fun ha => ?_,fun ha _ hr => ha.trans hr.le⟩
    by_contra! hk
    obtain ⟨r,h₁,h₂⟩ := exists_between hk
    exact h₂.not_ge (ha r h₁)
  have ht := tendsto_measure_biInter_gt (μ := μ) (s := A) (a := t)
    (fun r _ => (measurableSet_le hf measurable_const).nullMeasurableSet)
    (fun _ _ _ hij => hm hij) ⟨t+1,by linarith,measure_ne_top _ _⟩
  rw [he] at ht
  exact ge_of_tendsto (ENNReal.tendsto_toReal (measure_ne_top μ (A t)) |>.comp ht)
    (eventually_mem_nhdsWithin.mono fun r hr => h r hr)

theorem quartile_existence (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ t ∈ Icc (0:ℝ) 1, 1/4 ≤ μ.real {x | f x ≤ t} ∧ 3/4 ≤ μ.real {x | t ≤ f x} := by
  let S := {t : ℝ | 1/4 ≤ μ.real {x | f x ≤ t}}
  have h1 : (1:ℝ) ∈ S := by
    have he : {x | f x ≤ 1} = univ := eq_univ_of_forall fun x => (hb x).2
    norm_num [S,he]
  have h0 : 0 ∈ lowerBounds S := by
    intro t ht
    by_contra! hneg
    have he : {x | f x ≤ t} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      hneg.not_ge ((hb x).1.trans hx)
    norm_num [S,he] at ht
  have hne : S.Nonempty := ⟨1,h1⟩
  let t := sInf S
  refine ⟨t,⟨le_csInf hne h0,csInf_le ⟨0,h0⟩ h1⟩,sublevel_limit μ hf t (1/4) ?_,?_⟩
  · intro r hr
    obtain ⟨s,hs,hsr⟩ := exists_lt_of_csInf_lt hne hr
    exact le_trans (show 1/4 ≤ μ.real {x | f x ≤ s} from hs)
      (measureReal_mono fun _ hx => le_trans hx hsr.le)
  · have hh : {x | t ≤ f x} = {x | -f x ≤ -t} := by ext; simp
    rw [hh]
    apply sublevel_limit μ hf.neg (-t)
    intro r hr
    have h : -r ∉ S := fun h => (show t ≤ -r from csInf_le ⟨0,h0⟩ h).not_gt (by linarith)
    change ¬ 1/4 ≤ μ.real {x | f x ≤ -r} at h
    have hm := measureReal_add_measureReal_compl (μ := μ)
      (measurableSet_le hf (measurable_const (a := -r)))
    rw [probReal_univ] at hm
    have hsub : {x | f x ≤ -r}ᶜ ⊆ {x | -f x ≤ r} := by
      intro x hx
      change ¬ f x ≤ -r at hx
      change -f x ≤ r
      linarith
    exact le_trans (by linarith : 3/4 ≤ μ.real {x | f x ≤ -r}ᶜ) (measureReal_mono hsub)

end Midpoint
