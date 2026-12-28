-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Minima

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem enclosing_lower (a : Space n) (T : Frame n)
    (h : K ⊆ (fun x => a + T x) '' cube n) :
    vol K ≤ vol ((fun x => a + T x) '' cube n) := by
  have hc : Continuous (fun x => a + T x) := continuous_const.add T.continuous_of_finiteDimensional
  exact measureReal_mono h ((cube_body n).compact.image hc).measure_lt_top.ne

theorem boxVolume_bounds (hK : Body K) : vol K ≤ boxVolume K := by
  obtain ⟨r, hr⟩ := hK.compact.isBounded.exists_norm_le
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T := diagonal (fun _ : Fin n => R) (fun _ => hR)
  apply le_csInf
  · refine ⟨_, 0, T, ?_, rfl⟩
    intro x hx
    refine ⟨T.symm x, cube_mem.mpr (fun i => ?_), by simp⟩
    change |x i / R| ≤ 1
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact (norm_le_pi_norm x i).trans ((hr x hx).trans (le_max_right _ _))
  · rintro _ ⟨a, A, h, rfl⟩
    exact enclosing_lower a A h

theorem relativeLoss_nonneg (hK : Body K) : 0 ≤ relativeLoss K :=
  sub_nonneg.mpr ((div_le_one (hK.vol_pos.trans_le (boxVolume_bounds hK))).mpr
    (boxVolume_bounds hK))

theorem relativeLoss_box (h : parallelotope K) : relativeLoss K = 0 := by
  obtain ⟨T, rfl⟩ := h
  have hK := (cube_body n).frame T
  have h₁ := boxVolume_bounds hK
  have h₂ : boxVolume (T '' cube n) ≤ vol (T '' cube n) := by
    refine csInf_le ⟨vol (T '' cube n), ?_⟩ ?_
    · rintro _ ⟨a, A, h, rfl⟩
      exact enclosing_lower a A h
    · exact ⟨0, T, by simp, by simp⟩
  rw [relativeLoss, le_antisymm h₂ h₁, div_self hK.vol_pos.ne', sub_self]

/-- The analytic input about enclosing volume is continuity along paths of full bodies. -/
def LossContinuous (n : ℕ) : Prop :=
  ∀ P : Icc (0:ℝ) 1 → Set (Space n), (∀ t, Body (P t)) →
    (∀ t, Tendsto (fun u => Metric.hausdorffDist (P u) (P t)) (𝓝 t) (𝓝 0)) →
    Continuous (fun t => relativeLoss (P t))

/-- A path of minimizers has constant zero relative loss if one endpoint is a box.
The intermediate value theorem avoids choosing a first box on the path. -/
theorem min_loss_zero (hn : 2 ≤ n) (hlocal : LocalComparison) (hpath : ErosionPath)
    (hw : WeakComparison n) (hi : LensIntegrability n) (hc : LensContinuity n)
    (hg : BodyContinuity n) (hl : LossContinuous n) (hm : minimizer K) :
    relativeLoss K = 0 := by
  obtain ⟨P, hstart, hend, hbody, ht⟩ := hpath n hn K hm.1
  obtain ⟨c, ε, hc', he, hbound⟩ := (hlocal n hn).1
  refine le_antisymm (le_of_not_gt ?_) (relativeLoss_nonneg hm.1)
  intro hp
  let q := min (relativeLoss K) (min ε 1) / 2
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < min (relativeLoss K) (min ε 1) :=
    half_lt_self (lt_min hp (lt_min he zero_lt_one))
  obtain ⟨hK, he', h1⟩ := (show q < relativeLoss K ∧ q < ε ∧ q < 1 from by
    simpa only [lt_min_iff] using hq')
  let := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_Icc : IsPreconnected (Icc (0:ℝ) 1))
  have hv := intermediate_value_univ ⟨1, by simp⟩ ⟨0, by simp⟩
    (hl P (fun t => (hbody t).1) ht)
  obtain ⟨t, hqeq⟩ := hv (show q ∈ Icc (relativeLoss (P ⟨1, by simp⟩))
      (relativeLoss (P ⟨0, by simp⟩)) from by
    rw [relativeLoss_box hend, hstart]
    exact ⟨hq.le, hK.le⟩)
  change relativeLoss (P t) = q at hqeq
  have hmt := min_closure hw hi hc hg hm (hbody t).1 (hbody t).2
  have hd := (min_equalities hmt (hw _ hmt) (hi _ hmt.1)).2.2
  have hineq := hbound (P t) hmt.1 (hqeq.symm ▸ hq) (hqeq.symm ▸ he')
  rw [hd, hqeq] at hineq
  have hlog := Real.log_pos ((one_lt_div hq).mpr h1)
  exact (not_lt.mpr hineq) (by positivity)

/-- Reduction of the reverse implication to the local comparison, the path,
and the explicit geometric and analytic prerequisites below. -/
theorem rigidity_reverse (hn : 2 ≤ n) (hlocal : LocalComparison) (hpath : ErosionPath)
    (hi : LensIntegrability n) (hc : LensContinuity n) (hg : BodyContinuity n)
    (hl : LossContinuous n) (hex : ∃ H : Set (Space n), minimizer H)
    (hz : ∀ H : Set (Space n), Body H → relativeLoss H = 0 → parallelotope H)
    (hw : WeakComparison n) (K : Set (Space n)) (hK : Body K) :
    0 ≤ G K ∧ (G K = 0 ↔ parallelotope K) := by
  obtain ⟨H, hH⟩ := hex
  have hm := (min_equalities hH (hw H hH) (hi H hH.1)).1
  refine ⟨hm.ge.trans (hH.2 K hK), ?_, G_parallelotope⟩
  intro h
  have hmin : minimizer K := ⟨hK, fun J hJ => by rw [h, ← hm]; exact hH.2 J hJ⟩
  exact hz K hK (min_loss_zero hn hlocal hpath hw hi hc hg hl hmin)

end Midpoint
