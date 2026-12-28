-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseVolume

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] (E : EventList n ι)

def EventList.off (S : Finset (Fin n)) := E.remote S Finset.univ
def EventList.whole := E.pass Finset.univ
def EventList.isolated (e : ι) := E.fail e ∩ E.pass (E.off (E.site e))
def EventList.both (e f : ι) :=
  (E.fail e ∩ E.fail f) ∩ E.pass (E.off (E.site e ∪ E.site f))

theorem EventList.mem_off (S : Finset (Fin n)) (f : ι) :
    f ∈ E.off S ↔ Disjoint S (E.site f) := by simp [off,remote]

theorem EventList.off_anti : Antitone E.off := by
  intro S T h f hf
  exact (E.mem_off S f).mpr (((E.mem_off T f).mp hf).mono_left h)

omit [Fintype ι] in
theorem EventList.neighbor_mass [DecidableEq ι] {S T : Finset ι} :
    (∑ e ∈ S ∪ T, E.prob e) ≤ (∑ e ∈ S, E.prob e) + ∑ e ∈ T, E.prob e := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => E.prob_nonneg _)

omit [Fintype ι] in
theorem EventList.pair_uses (e f : ι) :
    Uses (E.site e ∪ E.site f) (E.fail e ∩ E.fail f) := by
  intro x y he
  exact and_congr (E.uses e x y fun i hi => he i (Finset.mem_union_left _ hi))
    (E.uses f x y fun i hi => he i (Finset.mem_union_right _ hi))

theorem EventList.isolated_meas (e : ι) : MeasurableSet (E.isolated e) :=
  (E.measurable e).inter (E.pass_meas _)

variable {E}

theorem SparseRegime.pair_bound (h : SparseRegime E k b) (e f : ι) :
    (Face.μ n).real (E.both e f) ≤
      (Face.μ n).real (E.fail e ∩ E.fail f) * (2*E.mass Finset.univ) := by
  classical
  rw [EventList.both,EventList.off,E.free (E.pair_uses e f) ((E.measurable e).inter (E.measurable f))]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  refine h.remote_le (T := E.adj e ∪ E.adj f) ?_ ?_
  · intro j _ hj
    rw [Finset.mem_union,E.mem_adj,E.mem_adj]
    by_contra! hh
    exact hj (Disjoint.sup_left hh.1 hh.2)
  exact E.neighbor_mass.trans (by linarith [h.touch e,h.touch f])

variable (E)
def EventList.picked (i : Fin n) (e : ι) :=
  E.fail e ∩ E.pass (E.off {i}) ∩
    E.pass ((E.through i).filter fun f => Fintype.equivFin ι f < Fintype.equivFin ι e)

theorem EventList.picked_meas (i : Fin n) (e : ι) : MeasurableSet (E.picked i e) :=
  ((E.measurable e).inter (E.pass_meas _)).inter (E.pass_meas _)

theorem EventList.through_or_off (i : Fin n) (e : ι) :
    e ∈ E.through i ↔ e ∉ E.off {i} := by
  simp [E.mem_through,E.mem_off]

theorem EventList.pick_one {i : Fin n} {x : Space n} (h : x ∈ E.pass (E.off {i}) \ E.whole) :
    ∃ e ∈ E.through i, x ∈ E.picked i e := by
  classical
  let T := (E.through i).filter fun e => x ∈ E.fail e
  have hn : T.Nonempty := by
    have hh : ¬∀ e ∈ (Finset.univ : Finset ι), x ∉ E.fail e := h.2
    push Not at hh
    obtain ⟨e,_,he⟩ := hh
    exact ⟨e,Finset.mem_filter.mpr ⟨(E.through_or_off i e).mpr fun ht => h.1 e ht he,he⟩⟩
  obtain ⟨e,he,he'⟩ := Finset.exists_min_image T (Fintype.equivFin ι) hn
  obtain ⟨ht,hx⟩ := Finset.mem_filter.mp he
  refine ⟨e,ht,⟨hx,h.1⟩,fun j hj hjx => ?_⟩
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact hj'.not_ge (he' j (Finset.mem_filter.mpr ⟨hj,hjx⟩))

theorem EventList.pick_unique {i : Fin n} {e f : ι} {x : Space n}
    (he : e ∈ E.through i) (hf : f ∈ E.through i) (hx : x ∈ E.picked i e)
    (hy : x ∈ E.picked i f) : e = f := by
  apply (Fintype.equivFin ι).injective
  exact le_antisymm
    (le_of_not_gt fun h => hx.2 f (Finset.mem_filter.mpr ⟨hf,h⟩) hy.1.1)
    (le_of_not_gt fun h => hy.2 e (Finset.mem_filter.mpr ⟨he,h⟩) hx.1.1)

theorem EventList.picked_subset {i : Fin n} {e : ι} (he : e ∈ E.through i) :
    E.picked i e ⊆ E.isolated e := by
  have hs : ({i} : Finset (Fin n)) ⊆ E.site e :=
    Finset.singleton_subset_iff.mpr ((E.mem_through i e).mp he)
  exact fun _ hx => ⟨hx.1.1,E.antitone (E.off_anti hs) hx.1.2⟩

theorem EventList.missed_subset [DecidableEq ι] {i : Fin n} {e : ι} (he : e ∈ E.through i) :
    E.isolated e \ E.picked i e ⊆ ⋃ f ∈ (E.adj e).erase e, E.both e f := by
  intro x hx
  have h : ∃ f, f ≠ e ∧ x ∈ E.fail f := by
    by_contra! hn
    refine hx.2 ⟨⟨hx.1.1,?_⟩,?_⟩
    · intro f hf
      by_cases hfe : f = e
      · subst f
        exact False.elim ((E.through_or_off i e).mp he hf)
      exact hn f hfe
    intro f hf
    exact hn f (fun hfe => (Finset.mem_filter.mp hf).2.ne (congrArg (Fintype.equivFin ι) hfe))
  obtain ⟨f,hf,hx'⟩ := h
  have hj : f ∈ E.adj e :=
    (E.mem_adj e f).mpr fun hh => hx.1.2 f ((E.mem_off _ _).mpr hh) hx'
  exact mem_biUnion (Finset.mem_erase.mpr ⟨hf,hj⟩)
    ⟨⟨hx.1.1,hx'⟩,E.antitone (E.off_anti Finset.subset_union_left) hx.1.2⟩

theorem EventList.picked_partition (i : Fin n) (f : Density n) (x : Space n) :
    (E.pass (E.off {i})).indicator f x - E.whole.indicator f x =
      ∑ e ∈ E.through i, (E.picked i e).indicator f x := by
  classical
  by_cases hx : x ∈ E.pass (E.off {i}) \ E.whole
  · obtain ⟨e,he,h₁⟩ := E.pick_one hx
    rw [indicator_of_mem hx.1,indicator_of_notMem hx.2,sub_zero,
      Finset.sum_eq_single_of_mem e he (fun j hj hj' => indicator_of_notMem
        (fun hy => hj' (E.pick_unique hj he hy h₁)) _),indicator_of_mem h₁]
  have hl (e : ι) (_he : e ∈ E.through i) : x ∉ E.picked i e := by
    intro h
    exact hx ⟨h.1.2,fun hp => hp e (Finset.mem_univ _) h.1.1⟩
  rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (hl e he) f]
  by_cases h : x ∈ E.whole
  · rw [indicator_of_mem (E.antitone (Finset.subset_univ (E.off {i})) h),
      indicator_of_mem h,sub_self]
  rw [indicator_of_notMem (show x ∉ E.pass (E.off {i}) from fun hs => hx ⟨hs,h⟩),
    indicator_of_notMem h,sub_zero]

def EventList.pairCost [DecidableEq ι] (e : ι) :=
  ∑ f ∈ (E.adj e).erase e, (Face.μ n).real (E.fail e ∩ E.fail f)

theorem SparseRegime.missed_bound [DecidableEq ι] {E : EventList n ι}
    (h : SparseRegime E k b) {i : Fin n} {e : ι} (he : e ∈ E.through i) :
    (Face.μ n).real (E.isolated e \ E.picked i e) ≤ E.pairCost e * (2*E.mass Finset.univ) := by
  have hu := measureReal_mono (μ := Face.μ n) (E.missed_subset he) (measure_ne_top _ _)
  refine (hu.trans (measureReal_biUnion_finset_le _ (E.both e))).trans ?_
  rw [EventList.pairCost,Finset.sum_mul]
  exact Finset.sum_le_sum fun f _ => h.pair_bound e f

end Midpoint
