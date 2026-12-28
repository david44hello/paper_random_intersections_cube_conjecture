-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.TenthCost

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def boxTail (a t : ℝ) : ℝ := if 1-a < |t| then 1 else 0

theorem boxTail_unit (a : ℝ) : UnitTest (boxTail a) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id.abs)
    measurable_const measurable_const,?_,?_⟩ <;> intro t <;> unfold boxTail <;> split <;> norm_num

theorem boxTail_even (a t : ℝ) : boxTail a (-t) = boxTail a t := by simp [boxTail]

theorem rowKernel_upper {x t : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) :
    rowKernel x t ≤ 2 - Real.log (1-t) := by
  have hs : 0 ≤ min x t := le_min hx.1 ht.1
  have hm : 0 ≤ max x t := hx.1.trans (le_max_left _ _)
  have hl := Real.log_nonpos (by linarith [ht.2] : 0 ≤ 1-t) (by linarith [ht.1])
  have h₁ := Real.log_le_log (sub_pos.mpr ht.2)
    (sub_le_sub_left (min_le_right x t) 1)
  rw [rowKernel,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_nonneg (show 1 ≤ 1+min x t by linarith),
    Real.log_nonneg (show 1 ≤ 1+max x t by linarith)]

theorem tail_primitive {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    Integrable ((Icc 0 a).indicator (fun u => 2-Real.log u)) seg ∧
    (∫ u, (Icc 0 a).indicator (fun u => 2-Real.log u) u ∂seg) ≤ 3 * D a := by
  have hi : IntervalIntegrable (fun u => 2-Real.log u) volume 0 a :=
    (intervalIntegrable_const).sub intervalIntegral.intervalIntegrable_log'
  have he : seg.restrict (Icc 0 a) = volume.restrict (Icc 0 a) := by
    rw [seg,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Icc_right ha.2)]
  constructor
  · rw [integrable_indicator_iff measurableSet_Icc]
    unfold IntegrableOn
    rw [he]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mp hi
  rw [integral_indicator measurableSet_Icc,he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha.1,intervalIntegral.integral_sub
      intervalIntegrable_const intervalIntegral.intervalIntegrable_log',intervalIntegral.integral_const,
    integral_log,smul_eq_mul,D]
  linarith [mul_nonpos_of_nonneg_of_nonpos ha.1 (Real.log_nonpos ha.1 ha.2)]

theorem rowKernel_int {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : MemLp (rowKernel x) 2 seg := by
  obtain ⟨a,hi,_⟩ := row_bound hx
  have hm : Measurable (fun t => rowKernel x t - a) := by unfold rowKernel; fun_prop
  have hk : MemLp (fun t => rowKernel x t-a) 2 seg :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  convert hk.add (memLp_const a) using 1
  ext t; simp

theorem twoStep_tail_nonneg {a x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    twoStep (boxTail a) x ≤ 3 * D a := by
  have hi : Integrable (fun t => boxTail a t * rowKernel x t) seg :=
    (boxTail_unit a).L2.integrable_mul (rowKernel_int hx)
  rw [twoStep_kernel (boxTail_unit a) (boxTail_even a) hx,← seg_reflect]
  obtain ⟨hj,he⟩ := tail_primitive ha
  refine (integral_mono_ae (seg_integrable_reflect _ hi) hj ?_).trans he
  filter_upwards [seg_ae_open] with t ht
  have ht' : 1-t ∈ Ico (0:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [boxTail,abs_of_nonneg ht'.1]
  split
  · rename_i h
    rw [one_mul,indicator_of_mem (show t ∈ Icc 0 a from ⟨ht.1.le,by linarith⟩)]
    simpa only [sub_sub_cancel] using rowKernel_upper hx ht'
  rw [zero_mul]
  by_cases h : t ∈ Icc 0 a
  · rw [indicator_of_mem h]; linarith [Real.log_nonpos ht.1.le ht.2.le]
  rw [indicator_of_notMem h]

theorem twoStep_tail {a x : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hx : |x| < 1) :
    twoStep (boxTail a) x ≤ 3 * D a := by
  have h := twoStep_tail_nonneg ha (show |x| ∈ Ico (0:ℝ) 1 from ⟨abs_nonneg _,hx⟩)
  rcases le_total 0 x with hp|hp
  · rwa [abs_of_nonneg hp] at h
  rwa [abs_of_nonpos hp,twoStep_even (boxTail_unit a) (boxTail_even a)] at h

variable {n : ℕ} {K : Set (Space n)} {τ : Space n}

/-- Coordinate thicknesses of a centered inner box. -/
structure FitsBox (K : Set (Space n)) (τ : Space n) : Prop where
  range : ∀ i, 0 ≤ τ i ∧ τ i < 1
  sub : Icc (fun j => -1 + τ j) (fun j => 1 - τ j) ⊆ K

theorem FitsBox.point (hf : FitsBox K τ) {x : Space n} (hx : ∀ j, |x j| ≤ 1-τ j) : x ∈ K := by
  apply hf.sub
  exact ⟨fun j => by linarith [(abs_le.mp (hx j)).1],fun j => (abs_le.mp (hx j)).2⟩

theorem FitsBox.le_D (hf : FitsBox K τ) (i : Fin n) : τ i ≤ Midpoint.D (τ i) := by
  obtain ⟨ha,hb⟩ := hf.range i
  rcases ha.eq_or_lt with h|h
  · rw [← h,D_zero]
  exact loss_le_D h hb.le

theorem FitsBox.missing (hf : FitsBox K τ) (hK : Inside K) (i : Fin n) (x : Space n) :
    1 - B K i x ≤ τ i + ∑ j, boxTail (τ j) (x j) := by
  have hl (j : Fin n) := (boxTail_unit (τ j)).lo (x j)
  by_cases h : ∀ j, |x j| ≤ 1-τ j
  · have he : Icc (-(1-τ i)) (1-τ i) ⊆ lineSet K i x := by
      intro t ht
      apply hf.point
      intro j
      by_cases e : j=i
      · subst j; rw [Function.update_self]; exact abs_le.mpr ht
      rw [Function.update_of_ne e]; exact h j
    have hp := measureReal_mono (μ := Face.marginal) he
    rw [mass_radius ⟨by linarith [(hf.range i).2],by linarith [(hf.range i).1]⟩] at hp
    change 1-τ i ≤ retention K i x at hp
    rw [retention_inside hK] at hp
    exact (show 1-B K i x ≤ τ i by linarith).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hl j))
  push Not at h
  obtain ⟨j,hj⟩ := h
  have he := Finset.single_le_sum (f := fun k => boxTail (τ k) (x k))
    (fun k _ => hl k) (Finset.mem_univ j)
  rw [show boxTail (τ j) (x j) = 1 from ite_eq_left hj] at he
  linarith [(hf.range i).1,(hK.range i x).1]

theorem integral_boxTail {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    (∫ t, boxTail a t ∂Face.marginal) = a := by
  have h : boxTail a = (Icc (-(1-a)) (1-a))ᶜ.indicator (1 : ℝ → ℝ) := by
    ext t
    simp only [boxTail,indicator,mem_compl_iff,mem_Icc,← abs_le,not_le,Pi.one_apply]
  rw [h,integral_indicator_one measurableSet_Icc.compl,
    measureReal_compl measurableSet_Icc,probReal_univ,
    mass_radius ⟨by linarith [ha.2],by linarith [ha.1]⟩,sub_sub_cancel]

theorem FitsBox.loss_le (hf : FitsBox K τ) (hK : Inside K) :
    loss K ≤ ∑ j, D (τ j) := by
  have h (x : Space n) : Kᶜ.indicator (1 : Density n) x ≤ ∑ j, boxTail (τ j) (x j) := by
    have hl (j : Fin n) := (boxTail_unit (τ j)).lo (x j)
    by_cases hx : x ∈ K
    · rw [indicator_of_notMem (show x ∉ Kᶜ from not_not.mpr hx)]
      exact Finset.sum_nonneg fun j _ => hl j
    have hn : ¬∀ j, |x j| ≤ 1-τ j := fun a => hx (hf.point a)
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    rw [indicator_of_mem (show x ∈ Kᶜ from hx)]
    exact (show (1 : Density n) x = boxTail (τ j) (x j) from (ite_eq_left hj).symm).le.trans
      (Finset.single_le_sum (f := fun k => boxTail (τ k) (x k))
        (fun k _ => hl k) (Finset.mem_univ j))
  have hi (j : Fin n) : Integrable (fun x : Space n => boxTail (τ j) (x j)) (Face.μ n) :=
    ((boxTail_unit _).comp (measurable_pi_apply j)).int
  have hm := hK.body.compact.measurableSet
  have he := integral_mono (unit_indicator hm.compl).int (integrable_finsetSum _ (fun j _ => hi j)) h
  rw [integral_indicator_one hm.compl,measureReal_compl hm,probReal_univ,mass_loss hK.body hK.sub,
    sub_sub_cancel,integral_finsetSum _ (fun j _ => hi j)] at he
  refine he.trans (Finset.sum_le_sum fun j _ => ?_)
  exact (transfer (measurePreserving_eval (fun _ => Face.marginal) j) (boxTail_unit _).meas).trans_le
    ((integral_boxTail ⟨(hf.range j).1,(hf.range j).2.le⟩).trans_le (hf.le_D j))

theorem FitsBox.front_le (hf : FitsBox K τ) (hK : Inside K) (i : Fin n) (s : Space n) :
    midpointAverage (fun z => 1-B K i z) s ≤
      τ i + ∑ j, frontAvg (boxTail (τ j)) (s j) := by
  let Z := fun z => s + offset s z
  have hz : Measurable Z := by unfold Z offset; fun_prop
  have hi (j : Fin n) : Integrable (fun z => boxTail (τ j) (Z z j)) (Face.μ n) :=
    ((boxTail_unit _).comp ((measurable_pi_apply j).comp hz)).int
  have hj := ((unit_complement (B_unit hK i)).comp hz).int (μ := Face.μ n)
  have he : (∫ z, 1-B K i (Z z) ∂Face.μ n) ≤
      ∫ z, τ i + ∑ j, boxTail (τ j) (Z z j) ∂Face.μ n :=
    integral_mono hj ((integrable_const _).add (integrable_finsetSum _ (fun j _ => hi j)))
      (fun z => hf.missing hK i (Z z))
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hi j)),
    integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun j _ => hi j)] at he
  refine he.trans_eq (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
  exact transfer (measurePreserving_eval (fun _ => Face.marginal) j)
    (f := fun t => boxTail (τ j) (s j + (1-|s j|)*t)) ((boxTail_unit _).meas.comp (by fun_prop))

theorem FitsBox.back_le (hf : FitsBox K τ) (hK : Inside K) (i : Fin n)
    {x : Space n} (hx : ∀ j, |x j| < 1) :
    (∫ y, midpointAverage (fun z => 1-B K i z) (mid (x,y)) ∂Face.μ n) ≤ 4 * ∑ j, D (τ j) := by
  have hi (j : Fin n) : Integrable
      (fun y : Space n => frontAvg (boxTail (τ j)) (mid (x,y) j)) (Face.μ n) :=
    ((front_unit (boxTail_unit _)).comp (show Measurable (fun y => mid (x,y) j) by unfold mid; fun_prop)).int
  have hj := ((unit_average (unit_complement (B_unit hK i))).comp
    (show Measurable (fun y => mid (x,y)) by unfold mid; fun_prop)).int (μ := Face.μ n)
  have he : (∫ y, midpointAverage (fun z => 1-B K i z) (mid (x,y)) ∂Face.μ n) ≤
      ∫ y, τ i + ∑ j, frontAvg (boxTail (τ j)) (mid (x,y) j) ∂Face.μ n :=
    integral_mono hj ((integrable_const _).add (integrable_finsetSum _ fun j _ => hi j))
      (fun y => hf.front_le hK i (mid (x,y)))
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hi j)),integral_const,
    probReal_univ,one_smul,integral_finsetSum _ (fun j _ => hi j)] at he
  have h₁ : τ i ≤ ∑ j, D (τ j) := (hf.le_D i).trans
    (Finset.single_le_sum (f := fun j => D (τ j))
      (fun j _ => D_nonneg (hf.range j).1 (hf.range j).2.le) (Finset.mem_univ i))
  have h₂ (j : Fin n) :
      (∫ y : Space n, frontAvg (boxTail (τ j)) (mid (x,y) j) ∂Face.μ n) ≤ 3*D (τ j) := by
    have hh := transfer (measurePreserving_eval (fun _ => Face.marginal) j)
      (f := fun t => frontAvg (boxTail (τ j)) ((x j+t)/2))
      ((front_unit (boxTail_unit _)).meas.comp (by fun_prop))
    simp only [mid,Pi.smul_apply,smul_eq_mul,Pi.add_apply,div_eq_inv_mul] at hh ⊢
    refine hh.trans_le ?_
    simpa only [twoStep,adjointAvg,div_eq_inv_mul] using
      twoStep_tail ⟨(hf.range j).1,(hf.range j).2.le⟩ (hx j)
  refine he.trans ((add_le_add h₁ (Finset.sum_le_sum (fun j _ => h₂ j))).trans_eq ?_)
  rw [← Finset.mul_sum]; ring

theorem FitsBox.uniform_cost (hf : FitsBox K τ) (hK : Inside K) (i : Fin n)
    {A : Density n} (hA : UnitTest A) {κ : ℝ} (hk : 0 < κ) :
    κ * badCost (B K i) A κ ≤ (∫ x, B K i x * A x ∂Face.μ n) * (4 * ∑ j, D (τ j)) := by
  refine (badCost_pair (B_unit hK i) hA hk).trans ?_
  have ha := (B_unit hK i).mul hA
  have hg := unit_average (unit_complement (B_unit hK i))
  have hi := (ha.comp measurable_fst).mul (hg.comp mid_continuous.measurable)
  rw [onPair,integral_prod _ hi.int,← integral_mul_const]
  refine integral_mono_ae (hi.int (μ := (Face.μ n).prod (Face.μ n))).integral_prod_left
    (ha.int.mul_const _) ?_
  filter_upwards [Face.ae_open_cube n] with x hx
  simp only [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (hf.back_le hK i (interior_cube_strict (mem_interior_iff_mem_nhds.mpr hx))) (ha.lo x)

theorem box_bad {κ ξ : ℝ} (hk : 0 < κ) (hx : 0 < ξ)
    (hf : FitsBox K τ) (hK : Inside K) (hp : loss K ≤ 1/2)
    (hs : (∑ j, D (τ j)) ≤ κ*ξ/8) (i : Fin n) {A : Density n} (hA : UnitTest A) :
    badCost (B K i) A κ / (1-loss K)^2 ≤
      ξ * ((∫ x, B K i x * A x ∂Face.μ n)/(1-loss K)) := by
  have ha : 0 ≤ ∫ x, B K i x * A x ∂Face.μ n := integral_nonneg ((B_unit hK i).mul hA).lo
  have hb := (hf.uniform_cost hK i hA hk).trans
    (mul_le_mul_of_nonneg_left (show 4 * ∑ j, D (τ j) ≤ κ*ξ/2 by linarith) ha)
  have h := bad_normalize (j := 4) (b := badCost (B K i) A κ) ha (loss_nonneg hK.sub)
    hp (C := 0) le_rfl hk hx (by simpa [mul_comm] using hb)
  simpa using h

end Midpoint
