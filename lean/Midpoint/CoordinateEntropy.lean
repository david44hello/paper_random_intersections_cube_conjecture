-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectionCharge
public import Midpoint.External.EmpiricalProcess.Entropy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped Topology
open EmpiricalProcess.EntropyMethod

variable {n : ℕ} {f : Density n}

def mulLog (x : ℝ) := x * Real.log x

@[fun_prop] theorem mulLog_cont : Continuous mulLog := Real.continuous_mul_log

def logMoment (f : Density n) (δ : ℝ) := ∫ s, mulLog (f s + δ) ∂centers n

def lineMean (f : Density n) (i : Fin n) (s : Space n) :=
  ∫ u, f (Function.update s i u) ∂triangular

theorem lineMean_unit (hf : UnitTest f) (i : Fin n) : UnitTest (lineMean f i) :=
  (hf.comp (show Measurable (fun q : Space n × ℝ => Function.update q.1 i q.2)
    from measurable_update')).avg

theorem mulLog_shift_bound (δ : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |mulLog (x+δ)| ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => mulLog (x+δ)) (Icc (0:ℝ) 1) by fun_prop)

theorem logMoment_lim (hf : UnitTest f) :
    Tendsto (logMoment f) (𝓝[>] (0:ℝ)) (𝓝 (logMoment f 0)) := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn
    mulLog_cont.continuousOn
  unfold logMoment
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

theorem logMoment_line (hf : UnitTest f) (i : Fin n) (δ : ℝ) :
    (∫ x, coordEntropy (fun _ => triangular) i (fun s => f s + δ) x ∂centers n) =
      logMoment f δ - logMoment (lineMean f i) δ := by
  obtain ⟨C,hC⟩ := mulLog_shift_bound δ
  let g := fun x => mulLog (f x+δ)
  have hm : Measurable g := mulLog_cont.measurable.comp (hf.meas.add_const δ)
  have hi : Integrable g (centers n) := bound_int hm (C := C) fun x => hC _ ⟨hf.lo _,hf.hi _⟩
  have hh := lineMean_unit hf i
  have hj : Integrable (fun x => mulLog (lineMean f i x+δ)) (centers n) :=
    bound_int (mulLog_cont.measurable.comp (hh.meas.add_const δ)) (C := C)
      fun x => hC _ ⟨hh.lo _,hh.hi _⟩
  have h₁ : Integrable (fun x => ∫ t, g (Function.update x i t) ∂triangular) (centers n) :=
    (((refresh_preserving (μ := triangular) i).integrable_comp hm.aestronglyMeasurable).mpr hi).integral_prod_left
  have he (x) : coordEntropy (fun _ => triangular) i (fun s => f s + δ) x =
      (∫ t, g (Function.update x i t) ∂triangular) - mulLog (lineMean f i x + δ) := by
    have ht : Integrable (fun t => f (Function.update x i t)) triangular :=
      (hf.comp (measurable_update x)).int
    rw [coordEntropy,EmpiricalProcess.EntropyMethod.entropy,
      integral_add ht (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  simp_rw [he]
  rw [integral_sub h₁ hj,centers,refresh_integral i hm hi]
  rfl

theorem logMoment_positive (hf : UnitTest f) {δ : ℝ} (hd : 0 < δ) :
    logMoment f δ - mulLog ((∫ x, f x ∂centers n) + δ) ≤
      ∑ i, (logMoment f δ - logMoment (lineMean f i) δ) := by
  have h := entropy_pi_le (fun _ : Fin n => triangular) (Z := fun x => f x+δ)
    (hf.meas.add_const δ) hd (C := 1+δ) (fun x =>
      ⟨le_add_of_nonneg_left (hf.lo x),add_le_add (hf.hi x) le_rfl⟩)
  simp_rw [← logMoment_line hf _ δ]
  refine le_trans ?_ h
  rw [EmpiricalProcess.EntropyMethod.entropy,integral_add hf.int (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact le_rfl

/-- Tensorization for the reference midpoint law, allowing exact zero densities. -/
theorem tensor_entropy (hf : UnitTest f) :
    logMoment f 0 - mulLog (∫ x, f x ∂centers n) ≤
      ∑ i, (logMoment f 0 - logMoment (lineMean f i) 0) := by
  have ht : Tendsto (fun δ => mulLog ((∫ x, f x ∂centers n) + δ))
      (𝓝[>] (0:ℝ)) (𝓝 (mulLog (∫ x, f x ∂centers n))) := by
    have hc : Continuous (fun δ => mulLog ((∫ x, f x ∂centers n)+δ)) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact le_of_tendsto_of_tendsto ((logMoment_lim hf).sub ht)
    (tendsto_finsetSum _ fun i _ => (logMoment_lim hf).sub
      (logMoment_lim (lineMean_unit hf i))) (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact logMoment_positive hf hδ)

variable {K : Set (Space n)}

theorem R₂_unit (hK : Body K) : UnitTest (R₂ K) := by
  rw [R₂_accept]
  exact ⟨accept_meas hK hK,fun _ => measureReal_nonneg,fun _ => measureReal_le_one⟩

theorem R₂_integral (hK : Body K) (hq : K ⊆ cube n) :
    (∫ s, R₂ K s ∂centers n) = (1-loss K)^2 := by
  have hm := hK.compact.measurableSet.prod hK.compact.measurableSet
  rw [R₂_accept]
  unfold accept
  exact (integral_section (μ := centers n) (ν := Face.μ n)
    (hm.preimage cubePair_cont.measurable)).trans (by
      rw [preimage_real (cubePair_preserving n) hm,measureReal_prod_prod,mass_loss hK hq,sq])

theorem R₂_entropy (hK : Body K) (hq : K ⊆ cube n) :
    logMoment (R₂ K) 0 - mulLog ((1-loss K)^2) ≤
      ∑ i, (logMoment (R₂ K) 0 - logMoment (lineMean (R₂ K) i) 0) := by
  rw [← R₂_integral hK hq]
  exact tensor_entropy (R₂_unit hK)

end Midpoint
