-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LensContinuity
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal TopologicalSpace
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

/-- Axis contacts and symmetry force the sup-norm ball of radius 1/n into K. -/
theorem core_subset (hn : 0 < n) (hc : Convex ℝ K)
    (hs : ∀ x ∈ K, -x ∈ K) (he : contacts K) :
    Metric.closedBall (0 : Space n) (n : ℝ)⁻¹ ⊆ K := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  let z := fun i : Fin n => ((n:ℝ) * x i) • (Pi.single i (1:ℝ) : Space n)
  have hn' : 0 < (n:ℝ) := by positivity
  have hz (i : Fin n) : z i ∈ K := by
    have hxi := (norm_le_pi_norm x i).trans hx
    have hle : |(n:ℝ) * x i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hn']
      exact (mul_le_mul_of_nonneg_left hxi hn'.le).trans_eq (mul_inv_cancel₀ hn'.ne')
    let a := (1 + (n:ℝ) * x i) / 2
    let b := (1 - (n:ℝ) * x i) / 2
    have ha : 0 ≤ a := by unfold a; linarith [(abs_le.mp hle).1]
    have hb : 0 ≤ b := by unfold b; linarith [(abs_le.mp hle).2]
    have h := hc (he i) (hs _ (he i)) ha hb (by unfold a b; ring)
    rwa [smul_neg, ← sub_eq_add_neg, ← sub_smul,
      show a-b = (n:ℝ) * x i by unfold a b; ring] at h
  have hsum : (∑ i : Fin n, (n:ℝ)⁻¹ • z i) = x := by
    ext j
    simp [Finset.sum_apply, z, Pi.single_apply, hn'.ne']
  rw [← hsum]
  apply hc.sum_mem (fun _ _ => by positivity) _ (fun i _ => hz i)
  simp [hn'.ne']

abbrev Bodies (n : ℕ) := NonemptyCompacts (Space n)

def normal (n : ℕ) : Set (Bodies n) :=
  {H | (H : Set (Space n)) ⊆ cube n ∧ contacts (H : Set (Space n)) ∧
    (∀ x ∈ H, -x ∈ H) ∧ Convex ℝ (H : Set (Space n))}

theorem normal_body (hn : 0 < n) {H : Bodies n} (h : H ∈ normal n) :
    Body (H : Set (Space n)) := by
  refine ⟨H.isCompact, h.2.2.2, ⟨0, ?_⟩, h.2.2.1⟩
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.closedBall_mem_nhds _
    (by positivity : 0 < (n:ℝ)⁻¹)) (core_subset hn h.2.2.2 h.2.2.1 h.2.1))

private theorem closed_preserves (f : Space n × Space n → Space n) (hf : Continuous f) :
    IsClosed {H : Bodies n | ∀ x ∈ H, ∀ y ∈ H, f (x,y) ∈ H} := by
  let F : Bodies n → Bodies n := fun H => (H ×ˢ H).map f hf
  have hF : Continuous F :=
    hf.nonemptyCompacts_map.comp (NonemptyCompacts.continuous_prod.comp
      (continuous_id.prodMk continuous_id))
  have he : {H : Bodies n | ∀ x ∈ H, ∀ y ∈ H, f (x,y) ∈ H} =
      {H | F H ⊔ H = H} := by
    ext H
    simp only [mem_ofPred_eq, sup_eq_right]
    constructor
    · rintro h _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact h x hx y hy
    · intro h x hx y hy
      exact h (show f (x,y) ∈ F H from ⟨(x,y), ⟨hx,hy⟩, rfl⟩)
  rw [he]
  exact isClosed_eq (hF.sup continuous_id) continuous_id

theorem normal_compact (n : ℕ) : IsCompact (normal n) := by
  have hsym : IsClosed {H : Bodies n | ∀ x ∈ H, -x ∈ H} := by
    have he : {H : Bodies n | ∀ x ∈ H, -x ∈ H} =
        {H : Bodies n | ∀ x ∈ H, ∀ _y ∈ H, -x ∈ H} := by
      ext H
      exact ⟨fun h x hx _ _ => h x hx, fun h x hx => h x hx x hx⟩
    rw [he]
    exact closed_preserves (fun z => -z.1) (by fun_prop)
  have hconv : IsClosed {H : Bodies n | Convex ℝ (H : Set (Space n))} := by
    have he : {H : Bodies n | Convex ℝ (H : Set (Space n))} =
        ⋂ (a : ℝ) (b : ℝ) (_ : 0 ≤ a) (_ : 0 ≤ b) (_ : a+b = 1),
        {H : Bodies n | ∀ x ∈ H, ∀ y ∈ H, a • x + b • y ∈ H} := by
      ext H
      simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h _ _ ha hb hab _ hx _ hy => h hx hy ha hb hab,
        fun h x hx y hy a b ha hb hab => h a b ha hb hab x hx y hy⟩
    rw [he]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        closed_preserves (fun z => a • z.1 + b • z.2) (by fun_prop)
  have hax : IsClosed {H : Bodies n | contacts (H : Set (Space n))} := by
    have he : {H : Bodies n | contacts (H : Set (Space n))} =
        {H : Bodies n | range (fun i : Fin n => (Pi.single i 1 : Space n)) ⊆ (H : Set (Space n))} := by
      ext H
      simp [contacts, range_subset_iff]
    rw [he]
    exact NonemptyCompacts.isClosed_supersets _
  exact (NonemptyCompacts.isCompact_subsets_of_isCompact (cube_body n).compact).inter_right
    (hax.inter (hsym.inter hconv))

theorem normal_nonempty (n : ℕ) : (normal n).Nonempty := by
  let H : Bodies n := ⟨⟨cube n, (cube_body n).compact⟩,
    (cube_body n).interiorNonempty.mono interior_subset⟩
  refine ⟨H, Subset.rfl, ?_, (cube_body n).symm, (cube_body n).convex⟩
  intro i
  apply cube_mem.mpr
  intro j
  by_cases hj : j = i <;> simp [hj]

theorem normal_G_continuous (hn : 0 < n) (hg : BodyContinuity n) :
    ContinuousOn (fun H : Bodies n => G (H : Set (Space n))) (normal n) := by
  classical
  intro H hH
  apply tendsto_iff_seq_tendsto.mpr
  intro P hp
  have hev := hp.eventually self_mem_nhdsWithin
  have hd := tendsto_iff_dist_tendsto_zero.mp (tendsto_nhdsWithin_iff.mp hp).1
  let Q j := if P j ∈ normal n then P j else H
  have hq (j) : Q j ∈ normal n := by unfold Q; split <;> assumption
  have heq : P =ᶠ[atTop] Q := by
    filter_upwards [hev] with j hj
    exact (ite_eq_left hj).symm
  have ht : Tendsto (fun j => dist (Q j) H) atTop (𝓝 0) := by
    apply hd.congr'
    filter_upwards [heq] with j hj
    rw [hj]
  have h := hg H (normal_body hn hH) (fun j => Q j) (fun j => normal_body hn (hq j)) ht
  apply h.congr'
  filter_upwards [heq] with j hj
  exact congrArg (fun U : Bodies n => G (U : Set (Space n))) hj.symm

/-- The normalization required for compactness need not attain boxVolume. -/
def Normalization (n : ℕ) : Prop :=
  ∀ K : Set (Space n), Body K → ∃ A : Frame n, A '' K ⊆ cube n ∧ contacts (A '' K)

theorem extreme_G (hn : 0 < n) (hnorm : Normalization n) (hg : BodyContinuity n) :
    (∃ H : Set (Space n), minimizer H) ∧
    (∃ C : ℝ, ∀ K : Set (Space n), Body K → ‖G K‖ ≤ C) := by
  have hcont := normal_G_continuous hn hg
  have hn' (K : Set (Space n)) (hK : Body K) : ∃ H ∈ normal n, G (H : Set (Space n)) = G K := by
    obtain ⟨A, hA, hcon⟩ := hnorm K hK
    have h := hK.frame A
    exact ⟨⟨⟨_, h.compact⟩, h.interiorNonempty.mono interior_subset⟩, ⟨hA, hcon,
      h.symm, h.convex⟩, G_linear hK A⟩
  obtain ⟨H, hH, hmin⟩ := (normal_compact n).exists_isMinOn (normal_nonempty n) hcont
  obtain ⟨Y, hY, hmax⟩ := (normal_compact n).exists_isMaxOn (normal_nonempty n) hcont.norm
  constructor
  · refine ⟨(H : Set (Space n)), normal_body hn hH, fun K hK => ?_⟩
    obtain ⟨U, hU, hu⟩ := hn' K hK
    exact (hmin hU).trans_eq hu
  · refine ⟨‖G (Y : Set (Space n))‖, fun K hK => ?_⟩
    obtain ⟨U, hU, hu⟩ := hn' K hK
    rw [← hu]
    exact hmax hU

theorem lens_integrability (hn : 0 < n) (hnorm : Normalization n) (hg : BodyContinuity n) :
    LensIntegrability n := by
  obtain ⟨C, hC⟩ := (extreme_G hn hnorm hg).2
  intro K hK
  let := midLaw_prob hK
  have hm := (lens_continuity_of_body hg K hK).aestronglyMeasurable
    (μ := midLaw K) isOpen_interior.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (midLaw_interior hK)] at hm
  apply Integrable.of_bound hm C
  filter_upwards [lens_full_ae hK] with s hs
  exact hC _ hs.1

end Midpoint
