-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements
public import Midpoint.Support.CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem uniform_restrict (hK : Body K) :
    uniform K = (volume K)⁻¹ • (volume.restrict K) := by
  have h : (fun x => ENNReal.ofReal (unif K x)) =
      K.indicator (fun _ => (volume K)⁻¹) := by
    funext x
    by_cases hx : x ∈ K
    · simp only [unif, indicator_of_mem hx]
      rw [ENNReal.ofReal_inv_of_pos hK.vol_pos, vol, Measure.real,
        ENNReal.ofReal_toReal hK.compact.measure_lt_top.ne]
    · simp [unif, hx]
  rw [uniform, law, h, withDensity_indicator hK.compact.measurableSet, withDensity_const]

theorem uniform_prob (hK : Body K) : IsProbabilityMeasure (uniform K) := by
  have hn : volume K ≠ 0 := by
    intro hz
    have := hK.vol_pos
    simp [vol, Measure.real, hz] at this
  constructor
  rw [uniform_restrict hK, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hn hK.compact.measure_lt_top.ne]

theorem uniform_interior (hK : Body K) : ∀ᵐ x ∂uniform K, x ∈ interior K := by
  rw [ae_iff, uniform_restrict hK, smul_apply, smul_eq_mul]
  change (volume K)⁻¹ * (volume.restrict K) (interior K)ᶜ = 0
  rw [Measure.restrict_apply isOpen_interior.measurableSet.compl]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (hK.convex.addHaar_frontier volume))
  rintro x ⟨hx, hx'⟩
  exact ⟨subset_closure hx', hx⟩

theorem mid_continuous : Continuous (mid (n := n)) := by
  unfold mid
  fun_prop

theorem midLaw_prob (hK : Body K) : IsProbabilityMeasure (midLaw K) := by
  let := uniform_prob hK
  exact (Measure.isProbabilityMeasure_map_iff mid_continuous.measurable.aemeasurable).mpr
    inferInstance

theorem mid_mem (hc : Convex ℝ K) {x y : Space n} (hx : x ∈ K) (hy : y ∈ K) :
    mid (x,y) ∈ K := by
  rw [mid, smul_add]
  exact hc hx hy (by norm_num) (by norm_num) (by norm_num)

theorem midLaw_interior (hK : Body K) : ∀ᵐ s ∂midLaw K, s ∈ interior K := by
  let := uniform_prob hK
  rw [midLaw, ae_map_iff (p := fun s => s ∈ interior K)
    mid_continuous.measurable.aemeasurable isOpen_interior.measurableSet]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (uniform_interior hK),
    Measure.quasiMeasurePreserving_snd.ae (uniform_interior hK)] with z hx hy
  exact mid_mem hK.convex.interior hx hy

theorem midLaw_open (hK : Body K) (U : Set (Space n)) (hU : IsOpen U)
    (hne : (U ∩ interior K).Nonempty) : 0 < midLaw K U := by
  let := uniform_prob hK
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.inter isOpen_interior) x hx
  have hpos : 0 < uniform K (Metric.ball x r) := by
    rw [uniform_restrict hK, smul_apply, smul_eq_mul,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_left.mpr (hball.trans (inter_subset_right.trans interior_subset))]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hK.compact.measure_lt_top.ne)
      (Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).ne'
  rw [midLaw, Measure.map_apply mid_continuous.measurable hU.measurableSet]
  have hin : Metric.ball x r ×ˢ Metric.ball x r ⊆ mid ⁻¹' U :=
    fun _ h => (hball (mid_mem (convex_ball _ _) h.1 h.2)).1
  refine lt_of_lt_of_le ?_ (measure_mono hin)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hpos.ne' hpos.ne'

end Midpoint
