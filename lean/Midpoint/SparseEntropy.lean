-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MissDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] {E : EventList n ι}
    {k b : ℕ} {x c : ℝ}

theorem mulLog_tangent (hx : 0 ≤ x) (hc : 0 < c) :
    c * Real.log c + (1 + Real.log c)*(x-c) ≤ mulLog x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,mulLog]; linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hc h)
  rw [Real.log_div hc.ne' h.ne'] at he
  have hf := mul_le_mul_of_nonneg_left he hx
  rw [mul_sub x (c/x),mul_div_cancel₀ _ h.ne'] at hf
  unfold mulLog
  linarith only [hf]

theorem mulLog_tangent_error (hx : 0 ≤ x) (h : x ≤ c) (hc : 0 < c) :
    mulLog x ≤ c * Real.log c + (1 + Real.log c)*(x-c) + c*(1-x/c)^(3/2:ℝ) := by
  have hp : 0 ≤ 1-x/c := sub_nonneg.mpr ((div_le_one hc).mpr h)
  have hu : 1-x/c ≤ 1 := sub_le_self _ (div_nonneg hx hc.le)
  have hs : (1-x/c)^2 ≤ (1-x/c)^(3/2:ℝ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' hp hu (by norm_num) (by norm_num)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hc.le))
  rcases hx.eq_or_lt with hz|hz
  · rw [← hz,mulLog,zero_div]; exact le_of_eq (by ring)
  have he := Real.log_le_sub_one_of_pos (div_pos hz hc)
  rw [Real.log_div hz.ne' hc.ne'] at he
  have hf := mul_le_mul_of_nonneg_left he hx
  unfold mulLog
  field_simp at hf ⊢
  linarith only [mul_le_mul_of_nonneg_left hf hx]

theorem entropy_against {f : ℝ → ℝ} (hf : UnitTest f) (hc : 0 ≤ c)
    (hb : ∀ t, f t ≤ c) :
    (∫ t, mulLog (f t) ∂triangular) - mulLog (∫ t, f t ∂triangular) ≤
      ∫ t, c*(1-f t/c)^(3/2:ℝ) ∂triangular := by
  rcases hc.eq_or_lt with hz|hp
  · have he (t) : f t = 0 := le_antisymm ((hb t).trans hz.ge) (hf.lo _)
    simp [he,← hz,mulLog]
  have hu : UnitTest (fun t => 1-f t/c) := by
    refine ⟨measurable_const.sub (hf.meas.div_const _),fun t => ?_,fun t => ?_⟩
    · exact sub_nonneg.mpr ((div_le_one hp).mpr (hb t))
    exact sub_le_self _ (div_nonneg (hf.lo _) hc)
  have hi := ((hu.rpow (by norm_num : (0:ℝ) ≤ 3/2)).int (μ := triangular)).const_mul c
  have hj : Integrable (fun t => f t-c) triangular := hf.int.sub (integrable_const _)
  have hk : Integrable (fun t => c*Real.log c + (1+Real.log c)*(f t-c)) triangular :=
    (integrable_const _).add (hj.const_mul _)
  have he : (∫ t, mulLog (f t) ∂triangular) ≤
      ∫ t, c*Real.log c + (1+Real.log c)*(f t-c) + c*(1-f t/c)^(3/2:ℝ) ∂triangular :=
    integral_mono hf.log_int (hk.add hi) fun t => mulLog_tangent_error (hf.lo t) (hb t) hp
  rw [integral_add hk hi,integral_add (integrable_const _) (hj.const_mul _),integral_const,integral_const_mul,
    integral_sub hf.int (integrable_const _),integral_const,probReal_univ,one_smul,one_smul] at he
  linarith only [he,mulLog_tangent (integral_nonneg (μ := triangular) hf.lo) hp]

omit [DecidableEq ι] in
theorem EventList.free_coord (E : EventList n ι) (i : Fin n) :
    i ∉ E.coords (E.off {i}) := by
  intro hi
  exact Finset.disjoint_left.mp (E.remote_sites {i} Finset.univ) (Finset.mem_singleton_self i) hi

omit [DecidableEq ι] in
theorem EventList.line_free (E : EventList n ι) (i : Fin n) (s : Space n) (t : ℝ) :
    E.chance (E.off {i}) (Function.update s i t) = E.chance (E.off {i}) s := by
  apply E.chance_reads
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun h => E.free_coord i (h ▸ hj)) _ _

omit [DecidableEq ι] in
theorem line_entropy_le (E : EventList n ι) (i : Fin n) :
    logMoment (E.chance Finset.univ) 0 - logMoment (lineMean (E.chance Finset.univ) i) 0 ≤
      ∫ s, E.dropCost (E.off {i}) Finset.univ s ∂centers n := by
  let f := E.chance Finset.univ
  let g := E.dropCost (E.off {i}) Finset.univ
  have hf : UnitTest f := E.chance_unit _
  have hg : UnitTest g := E.cost_unit (Finset.subset_univ _)
  have hh := lineMean_expected (g := fun s => mulLog (f s)) i
    (mulLog_cont.measurable.comp hf.meas) hf.log_int
  have hj := lineMean_expected i hg.meas hg.int
  change logMoment f 0 - logMoment (lineMean f i) 0 ≤ ∫ s, g s ∂centers n
  simp only [logMoment,add_zero]
  rw [← hh.2,← hj.2,← integral_sub hh.1 (lineMean_unit hf i).log_int]
  apply integral_mono (hh.1.sub (lineMean_unit hf i).log_int) hj.1
  intro s
  have hm : UnitTest (fun t => f (Function.update s i t)) := hf.comp (measurable_update s)
  have hp (t : ℝ) : f (Function.update s i t) ≤ E.chance (E.off {i}) s :=
    (E.chance_anti (Finset.subset_univ _) _).trans_eq (E.line_free i s t)
  change (∫ t, mulLog (f (Function.update s i t)) ∂triangular) -
    mulLog (lineMean f i s) ≤ ∫ t, E.dropCost (E.off {i}) Finset.univ (Function.update s i t) ∂triangular
  simp_rw [EventList.dropCost,EventList.drop,E.line_free]
  exact entropy_against hm ((E.chance_unit _).lo _) hp

omit [DecidableEq ι] in
theorem SparseRegime.entropy_cost (h : SparseRegime E k b) :
    logMoment (E.chance Finset.univ) 0 - mulLog (E.mass Finset.univ ^ 2) ≤
      (2*E.mass Finset.univ)^2 * ∑ i, E.lineExpense i := by
  rw [← E.chance_total]
  refine (tensor_entropy (E.chance_unit _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (line_entropy_le E i).trans ?_
  have hp := h.mass (E.off {i})
  have hv := E.expense_nonneg (Finset.subset_univ (E.off {i}))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (h.line_mass i) 2) hv)
  change _ ≤ E.mass (E.off {i})^2 * E.expense (E.off {i}) Finset.univ
  rw [EventList.expense,mul_div_cancel₀ _ (pow_pos hp _).ne']

end Midpoint
