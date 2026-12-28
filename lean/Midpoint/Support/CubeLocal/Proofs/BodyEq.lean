-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

theorem body_eq_of_null_symmdiff {n : ℕ} {K P : Set (Space n)}
    (hK : Body K) (hP : Body P) (h : vol ((K \ P) ∪ (P \ K)) = 0) : K = P := by
  have hKP_sub : (K \ P) ∪ (P \ K) ⊆ K ∪ P := fun x hx =>
    hx.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.1)
  have hKP_lt : volume (K ∪ P) < ⊤ := (hK.compact.union hP.compact).measure_lt_top
  have hfin : volume ((K \ P) ∪ (P \ K)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hKP_sub) hKP_lt)
  have hvol_zero : volume ((K \ P) ∪ (P \ K)) = 0 := by
    rw [vol, measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right hfin
  have hsubset : ∀ {A B : Set (Space n)}, Body A → Body B → volume (A \ B) = 0 → A ⊆ B := by
    intro A B hA hB hAB
    have hopen : IsOpen (interior A \ B) :=
      isOpen_interior.sdiff hB.compact.isClosed
    have hint_diff_sub : interior A \ B ⊆ A \ B :=
      fun _ hx => ⟨interior_subset hx.1, hx.2⟩
    have hnull : volume (interior A \ B) = 0 :=
      measure_mono_null hint_diff_sub hAB
    have hint_sub : interior A ⊆ B := by
      intro x hx
      by_contra hxB
      exact hopen.measure_ne_zero volume ⟨x, hx, hxB⟩ hnull
    have hcl_sub : closure (interior A) ⊆ B :=
      closure_minimal hint_sub hB.compact.isClosed
    have hA_sub_cl : A ⊆ closure (interior A) := by
      intro x hx
      rcases hA.interiorNonempty with ⟨y, hy⟩
      rcases mem_interior.mp hy with ⟨U, hUA, hUopen, hyU⟩
      rw [mem_closure_iff]
      intro O hO hxO
      let g : ℝ → Space n := fun t => (1 - t) • x + t • y
      have hg_cont : Continuous g :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hg0 : g 0 = x := by
        simp [g]
      have h0_mem : (0 : ℝ) ∈ g ⁻¹' O := by
        change g 0 ∈ O
        rw [hg0]
        exact hxO
      rcases Metric.isOpen_iff.mp (hO.preimage hg_cont) 0 h0_mem with ⟨ε, hε, hball⟩
      let t : ℝ := min (ε / 2) (1 / 2)
      have ht0 : 0 < t := lt_min (by linarith) (by linarith)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hgtO : g t ∈ O := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        exact htε
      have hgt_int : g t ∈ interior A := by
        let f : Space n → Space n := fun v => t⁻¹ • (v - (1 - t) • x)
        have hf_cont : Continuous f := by
          have h1 : Continuous (fun _ : Space n => t⁻¹) := continuous_const
          have h2a : Continuous (fun v : Space n => v) := continuous_id
          have h2b : Continuous (fun _ : Space n => (1 - t) • x) := continuous_const
          have h2 : Continuous (fun v : Space n => v - (1 - t) • x) := h2a.sub h2b
          dsimp only [f]
          exact h1.smul h2
        refine mem_interior.mpr ⟨f ⁻¹' U, ?_, hUopen.preimage hf_cont, ?_⟩
        · intro v hv
          have hvU : f v ∈ U := hv
          have hv_eq : (1 - t) • x + t • f v = v := by
            dsimp only [f]
            rw [smul_inv_smul₀ (ne_of_gt ht0)]
            abel
          rw [← hv_eq]
          exact hA.convex hx (hUA hvU) (by linarith) (le_of_lt ht0) (by ring)
        · change f (g t) ∈ U
          have hfg : f (g t) = y := by
            dsimp only [f, g]
            have hsub : (1 - t) • x + t • y - (1 - t) • x = t • y := by abel
            rw [hsub, inv_smul_smul₀ (ne_of_gt ht0)]
          rw [hfg]
          exact hyU
      exact ⟨g t, hgtO, hgt_int⟩
    exact hA_sub_cl.trans hcl_sub
  exact Set.Subset.antisymm
    (hsubset hK hP (measure_mono_null subset_union_left hvol_zero))
    (hsubset hP hK (measure_mono_null subset_union_right hvol_zero))

end CubeLocal
