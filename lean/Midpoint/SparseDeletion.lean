-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LocalEvents

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {ι : Type} (E : EventList n ι)

def EventList.nearby (S : Finset (Fin n)) (J : Finset ι) :=
  J.filter (fun e => ¬ Disjoint S (E.site e))

def EventList.remote (S : Finset (Fin n)) (J : Finset ι) :=
  J.filter (fun e => Disjoint S (E.site e))

theorem EventList.remote_sites (S : Finset (Fin n)) (J : Finset ι) :
    Disjoint S (E.coords (E.remote S J)) := by
  apply Finset.disjoint_left.mpr
  intro i hi ht
  obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp ht
  exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hi h

theorem EventList.free {A : Set (Space n)} {S : Finset (Fin n)} (h : Uses S A)
    (hm : MeasurableSet A) (J : Finset ι) :
    (Face.μ n).real (A ∩ E.pass (E.remote S J)) =
    (Face.μ n).real A * E.mass (E.remote S J) :=
  uses_independent h (E.pass_uses _) (E.remote_sites S J) hm (E.pass_meas _) Face.marginal

theorem EventList.prob_nonneg (e : ι) : 0 ≤ E.prob e := measureReal_nonneg
theorem EventList.mass_nonneg (J : Finset ι) : 0 ≤ E.mass J := measureReal_nonneg

theorem EventList.measure_remove {J F T : Finset ι} (hf : F ⊆ J)
    (ht : ∀ e ∈ J, e ∉ F → e ∈ T) :
    E.mass F - E.mass J ≤ ∑ e ∈ T, (Face.μ n).real (E.fail e ∩ E.pass F) := by
  have h : E.pass F \ E.pass J ⊆ ⋃ e ∈ T, E.fail e ∩ E.pass F := by
    intro x hx
    have hh : ¬∀ e ∈ J, x ∉ E.fail e := hx.2
    push Not at hh
    obtain ⟨e,he,hx'⟩ := hh
    exact mem_biUnion (ht e he fun h => hx.1 e h hx') ⟨hx',hx.1⟩
  rw [mass,mass,← measureReal_sdiff (E.antitone hf) (E.pass_meas J)]
  exact (measureReal_mono h (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le T (fun e => E.fail e ∩ E.pass F))

def EventList.small (J : Finset ι) : Prop :=
  ∀ e, (∑ f ∈ E.nearby (E.site e) J, E.prob f) ≤ 1/4

theorem EventList.small_mono {J F : Finset ι} (h : E.small J) (hs : F ⊆ J) : E.small F := by
  intro e
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun f _ _ => E.prob_nonneg f)) (h e)
  intro f hf
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨hs h₁,h₂⟩

theorem EventList.failure_le {J : Finset ι} (hs : E.small J) (e : ι) :
    (Face.μ n).real (E.fail e ∩ E.pass J) ≤ 2 * E.prob e * E.mass J := by
  induction J using Finset.strongInductionOn generalizing e with
  | _ J ih =>
    let F := E.remote (E.site e) J
    let T := E.nearby (E.site e) J
    have hf : F ⊆ J := Finset.filter_subset _ _
    have he : E.mass F ≤ 2 * E.mass J := by
      by_cases hh₀ : J ⊆ F
      · rw [Finset.Subset.antisymm hf hh₀]; linarith [E.mass_nonneg J]
      have h : F ⊂ J := ⟨hf,hh₀⟩
      have hh := E.measure_remove (T := T) hf (by
        intro f h₁ h₂
        exact Finset.mem_filter.mpr ⟨h₁,fun hh => h₂ (Finset.mem_filter.mpr ⟨h₁,hh⟩)⟩)
      have hu := hh.trans (Finset.sum_le_sum fun f _ => ih F h (E.small_mono hs hf) f)
      rw [← Finset.sum_mul,← Finset.mul_sum] at hu
      have ht : (∑ f ∈ T, E.prob f) ≤ 1/4 := hs e
      linarith only [hu,mul_le_mul_of_nonneg_right ht (E.mass_nonneg F)]
    have ha : E.fail e ∩ E.pass J ⊆ E.fail e ∩ E.pass F :=
      fun _ hx => ⟨hx.1,E.antitone hf hx.2⟩
    refine le_trans (measureReal_mono ha) ?_
    rw [show (Face.μ n).real (E.fail e ∩ E.pass F) = E.prob e * E.mass F from
      E.free (E.uses e) (E.measurable e) J]
    linarith only [mul_le_mul_of_nonneg_left he (E.prob_nonneg e)]

theorem EventList.delete_bound {J F T : Finset ι} (hs : E.small J)
    (hf : F ⊆ J) (ht : ∀ e ∈ J, e ∉ F → e ∈ T) :
    E.mass F - E.mass J ≤ 2 * (∑ e ∈ T, E.prob e) * E.mass F := by
  have hu := (E.measure_remove hf ht).trans
    (Finset.sum_le_sum fun e _ => E.failure_le (E.small_mono hs hf) e)
  rw [← Finset.sum_mul,← Finset.mul_sum] at hu
  exact hu

theorem EventList.delete_le_two {J F T : Finset ι} (hs : E.small J)
    (hf : F ⊆ J) (ht : ∀ e ∈ J, e ∉ F → e ∈ T)
    (hT : (∑ e ∈ T, E.prob e) ≤ 1/4) : E.mass F ≤ 2*E.mass J := by
  linarith only [E.delete_bound hs hf ht,mul_le_mul_of_nonneg_right hT (E.mass_nonneg F)]

theorem EventList.mass_positive {J : Finset ι} (hs : E.small J)
    (hp : ∀ e, E.prob e ≤ 1/4) : 0 < E.mass J := by
  classical
  induction J using Finset.induction_on with
  | empty => rw [E.mass_empty]; norm_num
  | @insert e J _ ih =>
    have hf : J ⊆ insert e J := Finset.subset_insert _ _
    have h := E.delete_le_two (T := {e}) hs hf
      (by intro f h₁ h₂; simpa [h₂] using h₁) (by simpa using hp e)
    linarith only [h,ih (E.small_mono hs hf)]

end Midpoint
