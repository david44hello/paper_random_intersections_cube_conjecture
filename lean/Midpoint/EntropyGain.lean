-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FiberPivots

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped Topology

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def xlogAvg (μ : Measure α) (f : α → ℝ) (δ : ℝ) := ∫ x, mulLog (f x + δ) ∂μ

theorem xlog_int {f : α → ℝ} (hf : UnitTest f) (δ : ℝ) :
    Integrable (fun x => mulLog (f x + δ)) μ := by
  obtain ⟨C,hC⟩ := mulLog_shift_bound δ
  exact bound_int (mulLog_cont.measurable.comp (hf.meas.add_const _)) (C := C)
    fun x => hC _ ⟨hf.lo x,hf.hi x⟩

theorem xlog_lim {f : α → ℝ} (hf : UnitTest f) (μ : Measure α) [IsProbabilityMeasure μ] :
    Tendsto (xlogAvg μ f) (𝓝[>] (0:ℝ)) (𝓝 (xlogAvg μ f 0)) := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    mulLog_cont.continuousOn
  unfold xlogAvg
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun δ =>
      (mulLog_cont.measurable.comp (hf.meas.add_const δ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with δ hδ hδ'
    exact ae_of_all _ fun s => hc _ ⟨add_nonneg (hf.lo _) (le_of_lt hδ),
      (add_le_add (hf.hi s) (le_of_lt hδ')).trans_eq (by norm_num)⟩
  · exact integrable_const _
  exact ae_of_all _ fun x => (mulLog_cont.tendsto _).comp
    (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))

variable {F : α × β → ℝ}

theorem entropy_sections (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : UnitTest F) (δ : ℝ) :
    (∫ x, EmpiricalProcess.EntropyMethod.entropy ν (fun y => F (x,y) + δ) ∂μ) =
      xlogAvg (μ.prod ν) F δ - xlogAvg μ (fun x => ∫ y, F (x,y) ∂ν) δ := by
  have hi := xlog_int (μ := μ.prod ν) h δ
  have hj := xlog_int (μ := μ) (h.avg (μ := ν)) δ
  have he x : EmpiricalProcess.EntropyMethod.entropy ν (fun y => F (x,y)+δ) =
      (∫ y, mulLog (F (x,y)+δ) ∂ν) - mulLog ((∫ y, F (x,y) ∂ν)+δ) := by
    have ht : Integrable (fun y => F (x,y)) ν := (h.comp measurable_prodMk_left).int
    rw [EmpiricalProcess.EntropyMethod.entropy,integral_add ht (integrable_const _),
      integral_const,probReal_univ,one_smul]
    rfl
  simp_rw [he]
  rw [integral_sub hi.integral_prod_left hj,xlogAvg,integral_prod _ hi]
  rfl

theorem prod_gain (h : UnitTest F) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ y, mulLog (∫ x, F (x,y) ∂μ) ∂ν) + (∫ x, mulLog (∫ y, F (x,y) ∂ν) ∂μ) ≤
    (∫ x, ∫ y, mulLog (F (x,y)) ∂ν ∂μ) + mulLog (∫ x, ∫ y, F (x,y) ∂ν ∂μ) := by
  have h' : UnitTest (fun p : β × α => F (p.2,p.1)) := h.comp measurable_swap
  let m := ∫ p, F p ∂μ.prod ν
  have he (δ : ℝ) (hd : 0 < δ) :
      xlogAvg ν (fun y => ∫ x, F (x,y) ∂μ) δ + xlogAvg μ (fun x => ∫ y, F (x,y) ∂ν) δ ≤
      xlogAvg (μ.prod ν) F δ + mulLog (m+δ) := by
    have h₁ := EmpiricalProcess.EntropyMethod.entropy_prod_le (μ := μ) (ν := ν)
      (Z := fun p => F p + δ) (h.meas.add_const δ) hd (C := 1+δ)
      (fun p => ⟨le_add_of_nonneg_left (h.lo p),add_le_add (h.hi p) le_rfl⟩)
    rw [entropy_sections ν μ h' δ,entropy_sections μ ν h δ] at h₁
    have hs : xlogAvg (ν.prod μ) (fun p => F (p.2,p.1)) δ = xlogAvg (μ.prod ν) F δ :=
      integral_prod_swap (fun p => mulLog (F p+δ))
    have ht : EmpiricalProcess.EntropyMethod.entropy (μ.prod ν) (fun p => F p+δ) =
        xlogAvg (μ.prod ν) F δ - mulLog (m+δ) := by
      rw [EmpiricalProcess.EntropyMethod.entropy,integral_add h.int (integrable_const _),
        integral_const,probReal_univ,one_smul]
      rfl
    rw [hs,ht] at h₁
    linarith only [h₁]
  have ht : Tendsto (fun δ => mulLog (m+δ)) (𝓝[>] (0:ℝ)) (𝓝 (mulLog m)) := by
    have hc : Continuous (fun δ => mulLog (m+δ)) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hl := le_of_tendsto_of_tendsto
    ((xlog_lim (h'.avg (μ := μ)) ν).add (xlog_lim (h.avg (μ := ν)) μ))
    ((xlog_lim h (μ.prod ν)).add ht) (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact he δ hδ)
  unfold xlogAvg m at hl
  rw [integral_prod _ (xlog_int h 0),integral_prod _ h.int] at hl
  simpa only [add_zero] using hl

end Midpoint
