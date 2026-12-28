-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseFrac

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {ι : Type} (E : EventList n ι)

def EventList.accepted (J : Finset ι) (s : Space n) :=
  {z | cubePair (s,z) ∈ E.pass J ×ˢ E.pass J}

def EventList.chance (J : Finset ι) (s : Space n) :=
  (Face.μ n).real (E.accepted J s)

def EventList.denied (e : ι) (s : Space n) :=
  {z | (cubePair (s,z)).1 ∈ E.fail e ∨ (cubePair (s,z)).2 ∈ E.fail e}

def EventList.miss (e : ι) (s : Space n) := (Face.μ n).real (E.denied e s)

def EventList.drop (F J : Finset ι) (s : Space n) :=
  1-E.chance J s / E.chance F s

def EventList.dropCost (F J : Finset ι) (s : Space n) :=
  E.chance F s * (E.drop F J s)^(3/2:ℝ)

def EventList.expense (F J : Finset ι) :=
  (∫ s, E.dropCost F J s ∂centers n)/(E.mass F)^2

theorem EventList.accepted_meas (J : Finset ι) (s : Space n) :
    MeasurableSet (E.accepted J s) :=
  ((E.pass_meas J).prod (E.pass_meas J)).preimage (by fun_prop : Measurable (fun z => cubePair (s,z)))

theorem EventList.chance_unit (J : Finset ι) : UnitTest (E.chance J) :=
  ⟨real_section (((E.pass_meas J).prod (E.pass_meas J)).preimage cubePair_cont.measurable),
    fun _ => measureReal_nonneg,fun _ => measureReal_le_one⟩

theorem EventList.denied_joint (e : ι) :
    MeasurableSet {p : Space n × Space n | p.2 ∈ E.denied e p.1} :=
  ((E.measurable e).preimage cubePair_cont.measurable.fst).union
    ((E.measurable e).preimage cubePair_cont.measurable.snd)

theorem EventList.miss_unit (e : ι) : UnitTest (E.miss e) :=
  ⟨real_section (E.denied_joint e),fun _ => measureReal_nonneg,fun _ => measureReal_le_one⟩

theorem EventList.chance_total (J : Finset ι) :
    (∫ s, E.chance J s ∂centers n) = E.mass J ^ 2 := by
  have hm := (E.pass_meas J).prod (E.pass_meas J)
  exact (integral_section (μ := centers n) (ν := Face.μ n)
    (hm.preimage cubePair_cont.measurable)).trans (by
      rw [preimage_real (cubePair_preserving n) hm,measureReal_prod_prod,sq]
      rfl)

theorem EventList.accepted_anti {F J : Finset ι} (hf : F ⊆ J) (s : Space n) :
    E.accepted J s ⊆ E.accepted F s :=
  fun _ hx => ⟨E.antitone hf hx.1,E.antitone hf hx.2⟩

theorem EventList.chance_anti {F J : Finset ι} (hf : F ⊆ J) (s : Space n) :
    E.chance J s ≤ E.chance F s := measureReal_mono (E.accepted_anti hf s)

theorem EventList.drop_unit {F J : Finset ι} (hf : F ⊆ J) : UnitTest (E.drop F J) := by
  have h := E.chance_unit F
  have k := E.chance_unit J
  refine ⟨measurable_const.sub (k.meas.div h.meas),fun s => sub_nonneg.mpr ?_,
    fun s => sub_le_self _ (div_nonneg (k.lo _) (h.lo _))⟩
  rcases (h.lo s).eq_or_lt with hz|hp
  · simp [← hz]
  exact (div_le_one hp).mpr (E.chance_anti hf s)

theorem EventList.cost_unit {F J : Finset ι} (hf : F ⊆ J) : UnitTest (E.dropCost F J) :=
  (E.chance_unit F).mul ((E.drop_unit hf).rpow (by norm_num))

theorem EventList.expense_nonneg {F J : Finset ι} (hf : F ⊆ J) : 0 ≤ E.expense F J :=
  div_nonneg (integral_nonneg (E.cost_unit hf).lo) (sq_nonneg _)

theorem EventList.drop_identity {F J : Finset ι} (hf : F ⊆ J) (s : Space n) :
    E.chance F s * E.drop F J s = E.chance F s - E.chance J s := by
  rw [drop,mul_sub,mul_one]
  rcases (E.chance_unit F).lo s |>.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,le_antisymm ((E.chance_anti hf s).trans hz.ge) ((E.chance_unit J).lo s)]
  rw [mul_div_cancel₀ _ hp.ne']

theorem cubePair_agree {S : Finset (Fin n)} {x y z w : Space n}
    (h : ∀ i ∈ S, x i = y i) (h' : ∀ i ∈ S, z i = w i) (i) (hi : i ∈ S) :
    (cubePair (x,z)).1 i = (cubePair (y,w)).1 i ∧
    (cubePair (x,z)).2 i = (cubePair (y,w)).2 i := by
  simp [cubePair,offset,h i hi,h' i hi]

theorem EventList.accepted_uses (J : Finset ι) (s : Space n) :
    Uses (E.coords J) (E.accepted J s) := by
  intro z w h
  have he := cubePair_agree (x := s) (y := s) (fun _ _ => rfl) h
  exact and_congr (E.pass_uses J _ _ fun i hi => (he i hi).1)
    (E.pass_uses J _ _ fun i hi => (he i hi).2)

theorem EventList.denied_uses (e : ι) (s : Space n) :
    Uses (E.site e) (E.denied e s) := by
  intro z w h
  have he := cubePair_agree (x := s) (y := s) (fun _ _ => rfl) h
  exact or_congr (E.uses e _ _ fun i hi => (he i hi).1)
    (E.uses e _ _ fun i hi => (he i hi).2)

theorem EventList.chance_reads (J : Finset ι) : Reads (E.coords J) (E.chance J) := by
  intro x y h
  have he : E.accepted J x = E.accepted J y := by
    ext z
    have ht := cubePair_agree (z := z) (w := z) h (fun _ _ => rfl)
    exact and_congr (E.pass_uses J _ _ fun i hi => (ht i hi).1)
      (E.pass_uses J _ _ fun i hi => (ht i hi).2)
  rw [chance,chance,he]

theorem EventList.miss_reads (e : ι) : Reads (E.site e) (E.miss e) := by
  intro x y h
  have he : E.denied e x = E.denied e y := by
    ext z
    have ht := cubePair_agree (z := z) (w := z) h (fun _ _ => rfl)
    exact or_congr (E.uses e _ _ fun i hi => (ht i hi).1)
      (E.uses e _ _ fun i hi => (ht i hi).2)
  rw [miss,miss,he]

end Midpoint
