-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorScore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b d : ℕ} {F : Cuts n m}

structure SectorModel (F : Cuts n m) (i : Fin n) (d : ℕ) where
  σ : Fin d ↪ Fin n
  j : Fin d
  center : σ j = i
  sites : Finset.univ.map σ = F.ball i
  B : Set (Space d)
  body : Body B
  inside : B ⊆ cube d
  axis : contacts B
  test : ∀ x ∈ cube n, x ∈ F.active i ↔ project σ x ∉ B

theorem Cuts.sparse.local_model (h : F.sparse k b) (i : Fin n) :
    ∃ d, d ≤ cutK k b ∧ Nonempty (SectorModel F i d) := by
  classical
  let S := F.ball i
  have hi : i ∈ S := F.star_ball i (F.center_star i)
  let d := Fintype.card S
  let u : S ≃ Fin d := Fintype.equivFin S
  let σ : Fin d ↪ Fin n := ⟨fun j => (u.symm j).val,fun _ _ he =>
    u.symm.injective (Subtype.ext he)⟩
  have hs : Finset.univ.map σ = F.ball i := by
    ext l
    rw [Finset.mem_map]
    exact ⟨fun ⟨j,_,hj⟩ => hj ▸ (u.symm j).property,
      fun hl => ⟨u ⟨l,hl⟩,Finset.mem_univ _,congrArg Subtype.val (u.symm_apply_apply ⟨l,hl⟩)⟩⟩
  have hd : d ≤ cutK k b := by
    have ht := h.degree.size (Sum.inl i)
    change (F.ball i).card ≤ cutK k b at ht
    simpa [d,S] using ht
  let J := F.link i
  let R := fun e : J => F.region e.val
  have hmem (e : J) (l : Fin (F.size e.val)) : F.idx e.val l ∈ S :=
    F.star_ball i (F.edge_star ((F.mem_link _ _).mp e.property)
      ((F.mem_edge _ _).mpr ⟨l,rfl⟩))
  let τ : ∀ e : J, Fin (F.size e.val) ↪ Fin d := fun e =>
    ⟨fun l => u ⟨F.idx e.val l,hmem e l⟩,fun _ _ he =>
      (F.idx e.val).injective (congrArg Subtype.val (u.injective he))⟩
  have ht (e : J) (x : Space n) : project (τ e) (project σ x) = project (F.idx e.val) x := by
    ext j
    exact congrArg x (congrArg Subtype.val (u.symm_apply_apply ⟨F.idx e.val j,hmem e j⟩))
  have hb (e : J) : Body (R e) := (h.1 e.val).2.2.1
  refine ⟨d,hd,⟨σ,u ⟨i,hi⟩,congrArg Subtype.val (u.symm_apply_apply ⟨i,hi⟩),hs,cutIntersection R τ,
    cuts_intersection_body τ hb,fun _ hx => hx.1,cut_contacts τ hb
      (fun e => (h.1 e.val).2.2.2.2),?_⟩⟩
  intro x hx
  constructor
  · intro ha hB
    obtain ⟨e,he⟩ := mem_iUnion.mp ha
    obtain ⟨he,hx'⟩ := mem_iUnion.mp he
    have hf := hB.2 ⟨e,he⟩
    rw [ht] at hf
    exact hx' hf
  intro hB
  by_contra ha
  refine hB ⟨project_cube _ hx,fun e => ?_⟩
  rw [ht]
  by_contra he
  exact ha (mem_biUnion e.property he)

variable {i : Fin n}

theorem SectorModel.loss_eq (M : SectorModel F i d) :
    loss M.B = (Face.μ n).real (F.active i) :=
  (project_mass M.σ M.body M.inside M.test).symm

theorem SectorModel.identify (M : SectorModel F i d) :
    F.peak i =ᵐ[Face.μ n] project M.σ ⁻¹' sector M.B M.j := by
  filter_upwards [Face.ae_cube n] with x hx
  simp only [Cuts.peak,mem_inter_iff,mem_ofPred_eq,mem_preimage,sector,Set.mem_sdiff,
    M.test x hx,project_cube M.σ hx,true_and]
  refine and_congr_right fun _ => ?_
  rw [← M.sites]
  simp [project,M.center]

theorem SectorModel.mass_eq (M : SectorModel F i d) :
    F.peakMass i = (Face.μ d).real (sector M.B M.j) :=
  (measureReal_congr M.identify).trans
    (preimage_real (project_preserving M.σ) (sector_meas M.body _))

theorem SectorModel.integral (M : SectorModel F i d) {g : Space d → ℝ} (hg : Continuous g) :
    (∫ x in F.peak i, g (project M.σ x) ∂Face.μ n) = ∫ z in sector M.B M.j, g z ∂Face.μ d := by
  have hm := sector_meas M.body M.j
  rw [Measure.restrict_congr_set M.identify,← integral_indicator hm,
    ← transfer (project_preserving M.σ) (hg.measurable.indicator hm),
    ← integral_indicator (hm.preimage (project_cont M.σ).measurable)]
  rfl

theorem SectorModel.depth_eq (M : SectorModel F i d) :
    F.peakDepth i = sectorDepth M.B M.j := by
  rw [sectorDepth,← M.integral (by fun_prop)]
  simp [Cuts.peakDepth,project,M.center]

theorem SectorModel.local (M : SectorModel F i d) (h : F.sparse k b)
    {g : ℝ → ℝ} (hg : Continuous g) :
    h.events.localSum g (.inl i) = ∫ z in sector M.B M.j, ∑ j, g (z j) ∂Face.μ d := by
  change (∑ a ∈ F.ball i, ∫ x in F.peak i, g (x a) ∂Face.μ n) = _
  rw [← M.integral (by fun_prop),← M.sites, Finset.sum_map]
  exact (integral_finsetSum _ (fun j _ => (Face.int (hg.comp (continuous_apply (M.σ j)))).integrableOn)).symm

theorem SectorModel.direct (M : SectorModel F i d) (h : F.sparse k b) :
    h.events.localSum momentTerm (.inl i) - 2*h.events.prob (.inl i) =
      ∫ z in sector M.B M.j, score z ∂Face.μ d := by
  rw [M.local h momentTerm_cont]
  change _ - 2*F.peakMass i = _
  rw [M.mass_eq]
  have he (z : Space d) : (∑ j, momentTerm (z j)) = score z + 2 := by
    simp [score,momentTerm,sqNorm,Finset.sum_sub_distrib,← Finset.mul_sum]; ring
  simp_rw [he]
  rw [integral_add (Face.int score_cont).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul]
  ring

end Midpoint
