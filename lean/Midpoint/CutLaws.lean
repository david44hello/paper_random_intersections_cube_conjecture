-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CutPairs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped Topology
variable {n m k b d : ℕ} {F : Cuts n m}

def project (σ : Fin d ↪ Fin n) (x : Space n) : Space d := fun j => x (σ j)

@[fun_prop] theorem project_cont (σ : Fin d ↪ Fin n) : Continuous (project σ) := by
  unfold project; fun_prop

theorem project_preserving (σ : Fin d ↪ Fin n) :
    MeasurePreserving (project σ) (Face.μ n) (Face.μ d) := by
  classical
  let e := Equiv.ofInjective σ σ.injective
  have ha := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => Face.marginal)
    (fun i => i ∈ range σ)
  let _ : Fintype (range σ) := Subtype.fintype (fun i => i ∈ range σ)
  have hb := (measurePreserving_piCongrLeft (fun _ : range σ => Face.marginal) e).symm
  exact hb.comp (measurePreserving_fst.comp ha)

theorem project_cube (σ : Fin d ↪ Fin n) {x : Space n} (hx : x ∈ cube n) :
    project σ x ∈ cube d := cube_mem.mpr fun j => cube_mem.mp hx (σ j)

theorem project_mass (σ : Fin d ↪ Fin n) {B : Set (Space d)} (hB : Body B)
    (hq : B ⊆ cube d) {A : Set (Space n)} (ha : ∀ x ∈ cube n, x ∈ A ↔ project σ x ∉ B) :
    (Face.μ n).real A = loss B := by
  rw [← mass_hole hB hq,← preimage_real (project_preserving σ)
    ((cube_body _).compact.measurableSet.diff hB.compact.measurableSet)]
  apply measureReal_congr
  filter_upwards [Face.ae_cube n] with x hx
  simp [ha x hx,project_cube σ hx]

theorem Cuts.sparse.loss_region (h : F.sparse k b) (e : Fin m) :
    loss (F.region e) = F.fraction e := by
  rw [← F.mass_bad]
  exact (project_mass (F.idx e) (h.1 e).2.2.1 (h.1 e).2.2.2.1 (fun _ _ => Iff.rfl)).symm

def cutIntersection {ι : Type} {r : ι → ℕ} (R : ∀ a, Set (Space (r a)))
    (τ : ∀ a, Fin (r a) ↪ Fin d) :=
  {x ∈ cube d | ∀ a, project (τ a) x ∈ R a}

theorem cuts_intersection_body {ι : Type} [Finite ι] {r : ι → ℕ} {R : ∀ a, Set (Space (r a))}
    (τ : ∀ a, Fin (r a) ↪ Fin d) (h : ∀ a, Body (R a)) :
    Body (cutIntersection R τ) := by
  have he : cutIntersection R τ = cube d ∩ ⋂ a, (project (τ a)) ⁻¹' R a := by
    ext; simp [cutIntersection]
  refine ⟨?_,?_,⟨0,?_⟩,?_⟩
  · rw [he]
    exact (cube_body _).compact.inter_right
      (isClosed_iInter fun a => (h a).compact.isClosed.preimage (project_cont _))
  · intro x hx y hy u v hu hv huv
    exact ⟨(cube_body _).convex hx.1 hy.1 hu hv huv,
      fun a => (h a).convex (hx.2 a) (hy.2 a) hu hv huv⟩
  · rw [he,mem_interior_iff_mem_nhds]
    exact inter_mem (mem_interior_iff_mem_nhds.mp (zero_interior (cube_body _)))
      (iInter_mem.mpr fun a => (project_cont (τ a)).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp (zero_interior (h a))))
  exact fun x hx => ⟨(cube_body _).symm x hx.1,fun a => (h a).symm _ (hx.2 a)⟩

theorem cut_contacts {ι : Type} {r : ι → ℕ} {R : ∀ a, Set (Space (r a))}
    (τ : ∀ a, Fin (r a) ↪ Fin d) (h : ∀ a, Body (R a)) (hc : ∀ a, contacts (R a)) :
    contacts (cutIntersection R τ) := by
  intro i
  refine ⟨cube_mem.mpr (fun j => ?_),fun a => ?_⟩
  · by_cases hj : j = i <;> simp [hj,Pi.single_eq_of_ne]
  by_cases hi : i ∈ range (τ a)
  · obtain ⟨j,rfl⟩ := hi
    have he : project (τ a) (Pi.single (τ a j) 1) = Pi.single j 1 := by
      ext l
      by_cases hl : l = j
      · simp [project,hl]
      simp [project,Pi.single_eq_of_ne hl,Pi.single_eq_of_ne ((τ a).injective.ne hl)]
    rw [he]; exact hc a j
  have he : project (τ a) (Pi.single i 1) = 0 := by
    ext j; exact Pi.single_eq_of_ne (show τ a j ≠ i from fun he => hi ⟨j,he⟩) _
  rw [he]
  exact interior_subset (zero_interior (h a))

theorem Cuts.sparse.body (h : F.sparse k b) : Body F.body :=
  cuts_intersection_body (R := F.region) F.idx fun e => (h.1 e).2.2.1

end Midpoint
