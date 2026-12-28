-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MixtureComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {S T : Finset (Fin n)}

/-- The coordinates in S alone determine the value of f. -/
def Reads {α : Type} (S : Finset (Fin n)) (f : Space n → α) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def Uses (S : Finset (Fin n)) (A : Set (Space n)) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (x ∈ A ↔ y ∈ A)

def pickCoords (S : Finset (Fin n)) (p : Space n × Space n) : Space n :=
  fun i => if i ∈ S then p.1 i else p.2 i

theorem pick_preserving (S : Finset (Fin n)) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let ν := Measure.pi (fun _ : Fin n => μ)
    MeasurePreserving (pickCoords S) (ν.prod ν) ν := by
  intro ν
  let f (i : Fin n) (q : ℝ × ℝ) := if i ∈ S then q.1 else q.2
  have hf (i) : MeasurePreserving (f i) (μ.prod μ) μ := by
    by_cases h : i ∈ S
    · simp only [f,ite_eq_left h]; exact measurePreserving_fst
    simp only [f,ite_eq_right h]; exact measurePreserving_snd
  have he : MeasurePreserving (fun p : Fin n → ℝ × ℝ => fun i => f i (p i))
      (Measure.pi fun _ => μ.prod μ) ν := by
    refine ⟨Measurable.of_eval fun i => (hf i).measurable.comp (measurable_pi_apply i),?_⟩
    rw [Measure.pi_map_pi (f := f) (fun i => (hf i).measurable.aemeasurable)]
    simp_rw [fun i => (hf i).map_eq]
    rfl
  exact he.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => μ) (fun _ => μ)).symm

theorem reads_product {f g : Density n} (hf : Reads S f) (hg : Reads T g)
    (h : Disjoint S T) (hm : Measurable f) (hn : Measurable g)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ x, f x * g x ∂ν) = (∫ x, f x ∂ν) * ∫ x, g x ∂ν := by
  intro ν
  have he (p : Space n × Space n) : f (pickCoords S p) = f p.1 :=
    hf _ _ fun i hi => by simp [pickCoords,hi]
  have hh (p : Space n × Space n) : g (pickCoords S p) = g p.2 :=
    hg _ _ fun i hi => by
      have hn : i ∉ S := fun hs => Finset.disjoint_left.mp h hs hi
      simp [pickCoords,hn]
  rw [← transfer (pick_preserving S μ) (f := fun x => f x*g x) (hm.mul hn)]
  simp_rw [he,hh]
  exact integral_prod_mul f g

theorem Uses.indicator {A : Set (Space n)} (h : Uses S A) :
    Reads S (A.indicator (1 : Density n)) := by
  intro x y he
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx,indicator_of_mem ((h x y he).mp hx)]; rfl
  rw [indicator_of_notMem hx,indicator_of_notMem (mt (h x y he).mpr hx)]

theorem uses_independent {A B : Set (Space n)} (ha : Uses S A) (hb : Uses T B)
    (hd : Disjoint S T) (hm : MeasurableSet A) (hn : MeasurableSet B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let ν := Measure.pi (fun _ : Fin n => μ)
    ν.real (A ∩ B) = ν.real A * ν.real B := by
  intro ν
  have he (x) : A.indicator (1 : Density n) x * B.indicator (1 : Density n) x =
      (A ∩ B).indicator (1 : Density n) x := by
    by_cases h : x ∈ A <;> by_cases h' : x ∈ B <;> simp [h,h']
  have h := reads_product ha.indicator hb.indicator hd
    (measurable_one.indicator hm) (measurable_one.indicator hn) μ
  simp_rw [he,integral_indicator_one hm,integral_indicator_one hn,integral_indicator_one (hm.inter hn)] at h
  exact h

/-- A finite list of local failure events. The tests can be used outside
the cube, with a product law supported on the cube supplying the probabilities. -/
structure EventList (n : ℕ) (ι : Type) where
  site : ι → Finset (Fin n)
  fail : ι → Set (Space n)
  measurable : ∀ e, MeasurableSet (fail e)
  uses : ∀ e, Uses (site e) (fail e)

variable {ι : Type} (E : EventList n ι)

def EventList.pass (J : Finset ι) := {x | ∀ e ∈ J, x ∉ E.fail e}
def EventList.mass (J : Finset ι) := (Face.μ n).real (E.pass J)
def EventList.prob (e : ι) := (Face.μ n).real (E.fail e)
def EventList.coords (J : Finset ι) := J.biUnion E.site

theorem EventList.pass_meas (J : Finset ι) : MeasurableSet (E.pass J) := by
  rw [show E.pass J = ⋂ e ∈ (J:Set ι), (E.fail e)ᶜ by ext; simp [pass]]
  exact MeasurableSet.biInter (Finset.countable_toSet J) fun e _ => (E.measurable e).compl

theorem EventList.pass_uses (J : Finset ι) : Uses (E.coords J) (E.pass J) := by
  intro x y he
  have h (e) (he' : e ∈ J) := E.uses e x y fun i hi =>
    he i (Finset.mem_biUnion.mpr ⟨e,he',hi⟩)
  exact ⟨fun hx e he' hy => hx e he' ((h e he').mpr hy),
    fun hy e he' hx => hy e he' ((h e he').mp hx)⟩

theorem EventList.antitone : Antitone E.pass := by
  intro J K h x hx e he
  exact hx e (h he)

theorem EventList.mass_anti : Antitone E.mass :=
  fun _ _ h => measureReal_mono (E.antitone h)

theorem EventList.pass_empty : E.pass ∅ = univ := by ext; simp [pass]

theorem EventList.mass_empty : E.mass ∅ = 1 := by rw [mass,E.pass_empty,probReal_univ]

theorem EventList.pass_insert [DecidableEq ι] (e : ι) (J : Finset ι) :
    E.pass (insert e J) = E.pass J \ E.fail e := by
  ext x
  simp [pass,and_comm]

end Midpoint
