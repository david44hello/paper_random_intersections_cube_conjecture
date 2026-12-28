-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

/-- The cumulative integral of a strictly positive continuous density of
unit mass on `[a,b]` has the uniform distribution on `[0,1]`. -/
theorem cdf_transport {a b : ℝ} (hab : a < b) (q : ℝ → ℝ) (hq : Continuous q)
    (hp : ∀ x, 0 < q x) (hm : (∫ x in a..b, q x) = 1)
    (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ x in a..b, (if (∫ z in a..x, q z) ≤ c then q x else 0)) = c := by
  let F : ℝ → ℝ := fun x => ∫ z in a..x, q z
  have hd (x : ℝ) : HasDerivAt F (q x) x :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hF : Continuous F :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hs : StrictMonoOn F (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuousOn ?_
    intro x _
    rw [(hd x).deriv]
    exact hp x
  have ha : F a = 0 := by simp [F]
  have hb : F b = 1 := hm
  have hiv := intermediate_value_Icc hab.le hF.continuousOn
  rw [ha, hb] at hiv
  obtain ⟨t, ht, htc⟩ := hiv hc
  have hcut : EqOn (fun x => if F x ≤ c then q x else 0)
      ((Ioc a t).indicator q) (Ioc a b) := by
    intro x hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2⟩
    change (if F x ≤ c then q x else 0) = (Ioc a t).indicator q x
    rcases le_or_gt x t with hxt | htx
    · have hxc : F x ≤ c :=
        (hs.monotoneOn hx' ht hxt).trans_eq htc
      have hmem : x ∈ Ioc a t := ⟨hx.1, hxt⟩
      rw [ite_eq_left hxc, indicator_of_mem hmem]
    · have hcx : c < F x := by
        rw [← htc]
        exact hs ht hx' htx
      have hmem : x ∉ Ioc a t := fun h => (not_le_of_gt htx) h.2
      rw [ite_eq_right (not_le_of_gt hcx), indicator_of_notMem hmem]
  have hsub : Ioc a t ⊆ Ioc a b :=
    fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩
  change (∫ x in a..b, (if F x ≤ c then q x else 0)) = c
  rw [intervalIntegral.integral_of_le hab.le,
    setIntegral_congr_fun measurableSet_Ioc hcut,
    integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub,
    ← intervalIntegral.integral_of_le ht.1]
  exact htc

/-- The strict sublevel version of `cdf_transport`. Each level set of the
cumulative integral contains at most one point and has measure zero. -/
theorem cdf_transport_lt {a b : ℝ} (hab : a < b) (q : ℝ → ℝ) (hq : Continuous q)
    (hp : ∀ x, 0 < q x) (hm : (∫ x in a..b, q x) = 1)
    (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1) :
    (∫ x in a..b, (if (∫ z in a..x, q z) < c then q x else 0)) = c := by
  let F : ℝ → ℝ := fun x => ∫ z in a..x, q z
  have hs : StrictMono F := by
    apply strictMono_of_deriv_pos
    intro x
    have hd : HasDerivAt F (q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a x)
        hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
    rw [hd.deriv]
    exact hp x
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), F x ≠ c := by
    by_cases h : ∃ t, F t = c
    · obtain ⟨t, ht⟩ := h
      filter_upwards [volume.ae_ne t] with x hx
      exact fun hxc => hx (hs.injective (hxc.trans ht.symm))
    · exact Eventually.of_forall fun x hxc => h ⟨x, hxc⟩
  refine Eq.trans ?_ (cdf_transport hab q hq hp hm c hc)
  simp only [intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hne] with x hx
  change (if F x < c then q x else 0) = (if F x ≤ c then q x else 0)
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_left h, ite_eq_left h.le]
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_right (not_le_of_gt h)]

end Midpoint
