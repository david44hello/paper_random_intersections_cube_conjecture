-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Pointwise Topology

namespace Midpoint

variable {n : ℕ} {K H J : Set (Space n)} {s x : Space n}

def erode (K Z : Set (Space n)) : Set (Space n) := {x | ∀ z ∈ Z, x + z ∈ K}

theorem erode_add (K Z Y : Set (Space n)) :
    erode K (Z + Y) = erode (erode K Z) Y := by
  ext x
  constructor
  · intro h y hy z hz
    rw [add_assoc, add_comm y z]
    exact h _ (Set.add_mem_add hz hy)
  · rintro h _ ⟨z, hz, y, hy, rfl⟩
    change x + (z + y) ∈ K
    rw [add_comm z y, ← add_assoc]
    exact h y hy z hz

theorem lens_eq_erode (hc : Convex ℝ K) (s : Space n) :
    lens K s = erode K (segment ℝ (-s) s) := by
  ext x
  constructor
  · intro h z hz
    apply hc.segment_subset (show x + -s ∈ K from h.2) h.1
    exact (mem_segment_translate ℝ x).mpr hz
  · intro h
    exact ⟨h _ (right_mem_segment ℝ _ _), h _ (left_mem_segment ℝ _ _)⟩

theorem lens_subset (hc : Convex ℝ K) (s : Space n) : lens K s ⊆ K := by
  intro x hx
  exact hc.segment_subset hx.2 hx.1 (mem_segment_sub_add (𝕜 := ℝ) x s)

theorem convex_lens (hc : Convex ℝ K) (s : Space n) : Convex ℝ (lens K s) := by
  rw [lens_eq_erode hc]
  intro x hx y hy a b ha hb hab z hz
  have hh := hc (hx z hz) (hy z hz) ha hb hab
  rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul] at hh

theorem interior_lens (h₁ : x + s ∈ interior K) (h₂ : x - s ∈ interior K) :
    x ∈ interior (lens K s) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hp : Continuous (fun y : Space n => y + s) := by fun_prop
  have hm : Continuous (fun y : Space n => y - s) := by fun_prop
  exact inter_mem (hp.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h₁))
    (hm.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h₂))

theorem body_lens (hK : Body K) (hs : s ∈ interior K) : Body (lens K s) := by
  have hcl : IsClosed (lens K s) :=
    (hK.compact.isClosed.preimage (continuous_id.add (continuous_const (y := s)))).inter
      (hK.compact.isClosed.preimage (continuous_id.sub (continuous_const (y := s))))
  refine ⟨hK.compact.of_isClosed_subset hcl (lens_subset hK.convex s),
    convex_lens hK.convex s, ⟨0, interior_lens (by simpa using hs) ?_⟩, ?_⟩
  · rw [zero_sub, mem_interior_iff_mem_nhds]
    have ht : Tendsto (fun x : Space n => -x) (𝓝 (-s)) (𝓝 s) := by
      simpa using (continuous_neg.tendsto (-s))
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hs)] with y hy
    simpa using hK.symm _ hy
  · rintro x ⟨hp, hm⟩
    exact ⟨by simpa [neg_sub, sub_eq_neg_add] using hK.symm _ hm,
      by simpa [sub_eq_add_neg, add_comm] using hK.symm _ hp⟩

theorem Descendant.trans (h : Descendant K H) (h' : Descendant H J) :
    Descendant K J := by
  induction h' with
  | start => exact h
  | step _ hs ih => exact ih.step hs

theorem Descendant.body (h : Descendant K H) (hK : Body K) : Body H := by
  induction h with
  | start => exact hK
  | step _ hs ih => exact body_lens ih hs

/-- A centered zonotope, allowing the empty sum. -/
def zonotope : List (Space n) → Set (Space n)
  | [] => {0}
  | t :: ts => segment ℝ (-t) t + zonotope ts

theorem zero_mem_zonotope (ts : List (Space n)) : 0 ∈ zonotope ts := by
  induction ts with
  | nil => exact rfl
  | cons t ts ih =>
    have hz : 0 ∈ segment ℝ (-t) t := by simpa using mem_segment_sub_add (𝕜 := ℝ) (0 : Space n) t
    simpa [zonotope] using Set.add_mem_add hz ih

/-- A finite zonotope in the interior gives an actual descendant, before taking limits. -/
theorem erode_descendant (hK : Body K) (ts : List (Space n))
    (h : zonotope ts ⊆ interior K) : Descendant K (erode K (zonotope ts)) := by
  induction ts generalizing K with
  | nil =>
    have he : erode K (zonotope []) = K := by ext; simp [erode, zonotope]
    rw [he]
    exact Descendant.start
  | cons t ts ih =>
    have ht : t ∈ interior K := by
      simpa using h (Set.add_mem_add (right_mem_segment ℝ (-t) t) (zero_mem_zonotope ts))
    have hsub : zonotope ts ⊆ interior (lens K t) := by
      intro x hx
      apply interior_lens
      · rw [add_comm]
        exact h (Set.add_mem_add (right_mem_segment ℝ (-t) t) hx)
      · rw [sub_eq_add_neg, add_comm]
        exact h (Set.add_mem_add (left_mem_segment ℝ (-t) t) hx)
    rw [zonotope, erode_add, ← lens_eq_erode hK.convex]
    exact (Descendant.start.step ht).trans (ih (body_lens hK ht) hsub)

end Midpoint
