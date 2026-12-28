-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MidpointEvents

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [DecidableEq ι] (E : EventList n ι)

theorem EventList.single_cut (J : Finset ι) (e : ι) (s : Space n) :
    E.accepted (insert e J) s = E.accepted J s \ E.denied e s := by
  ext z
  simp only [accepted,denied,mem_ofPred_eq,mem_prod,pass_insert,Set.mem_sdiff]
  tauto

omit [DecidableEq ι] in
theorem EventList.difference {F J : Finset ι} (hf : F ⊆ J) (s : Space n) :
    E.chance F s - E.chance J s =
      (Face.μ n).real (E.accepted F s \ E.accepted J s) :=
  (measureReal_sdiff (E.accepted_anti hf s) (E.accepted_meas J s)).symm

theorem EventList.union_drop {F J T : Finset ι} (hf : F ⊆ J)
    (ht : ∀ e ∈ J, e ∉ F → e ∈ T) (s : Space n) :
    E.chance F s * E.drop F J s ≤
      ∑ e ∈ T, E.chance F s * E.drop F (insert e F) s := by
  have h : E.accepted F s \ E.accepted J s ⊆ ⋃ e ∈ T, E.accepted F s \ E.accepted (insert e F) s := by
    intro z hz
    by_contra hn
    have hall (e) (he : e ∈ J) :
        (cubePair (s,z)).1 ∉ E.fail e ∧ (cubePair (s,z)).2 ∉ E.fail e := by
      by_cases he' : e ∈ F
      · exact ⟨hz.1.1 e he',hz.1.2 e he'⟩
      have hp : z ∈ E.accepted (insert e F) s := by
        by_contra hh
        exact hn (mem_biUnion (ht e he he') ⟨hz.1,hh⟩)
      exact ⟨hp.1 e (Finset.mem_insert_self ..),hp.2 e (Finset.mem_insert_self ..)⟩
    exact hz.2 ⟨fun e he => (hall e he).1,fun e he => (hall e he).2⟩
  rw [E.drop_identity hf,E.difference hf]
  refine (measureReal_mono h (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le T (fun e => E.accepted F s \ E.accepted (insert e F) s)).trans_eq ?_)
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [E.drop_identity (Finset.subset_insert _ _),E.difference (Finset.subset_insert _ _)]

omit [DecidableEq ι] in
theorem sum_three_halves {f : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    {T : Finset ι} (hp : ∀ i, 0 ≤ f i) (h : x ≤ ∑ i ∈ T, f i)
    {D : ℝ} (hc : (T.card:ℝ) ≤ D) (hd : 1 ≤ D) :
    x^(3/2:ℝ) ≤ D^2 * ∑ i ∈ T, f i ^ (3/2:ℝ) := by
  rcases T.eq_empty_or_nonempty with ht|ht
  · subst T; simp at h
    rw [le_antisymm h hx]; norm_num
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T f ht
  have hb : x ≤ D*f j := by
    refine h.trans ((Finset.sum_le_sum (fun i hi => hmax i hi)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (hp _)
  have he := Real.rpow_le_rpow hx hb (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by linarith) (hp j)] at he
  exact he.trans (mul_le_mul
    ((Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (3/2:ℝ) ≤ 2)).trans_eq (Real.rpow_two _))
    (Finset.single_le_sum (f := fun i => f i^(3/2:ℝ)) (fun i _ => Real.rpow_nonneg (hp i) _) hj)
    (Real.rpow_nonneg (hp j) _) (sq_nonneg _))

theorem EventList.cost_union {F J T : Finset ι} (hf : F ⊆ J)
    (ht : ∀ e ∈ J, e ∉ F → e ∈ T) {D : ℝ} (hc : (T.card:ℝ) ≤ D) (hd : 1 ≤ D)
    (s : Space n) :
    E.dropCost F J s ≤ D^2 * ∑ e ∈ T, E.dropCost F (insert e F) s := by
  unfold dropCost
  rw [← Finset.mul_sum,mul_left_comm]
  rcases (E.chance_unit F).lo s |>.eq_or_lt with hz|hp
  · simp [← hz]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have h := E.union_drop hf ht s
  rw [← Finset.mul_sum] at h
  exact sum_three_halves ((E.drop_unit hf).lo s)
    (fun e => (E.drop_unit (Finset.subset_insert e F)).lo s) ((mul_le_mul_iff_right₀ hp).mp h) hc hd

theorem EventList.expense_union {F J T : Finset ι} (hf : F ⊆ J)
    (ht : ∀ e ∈ J, e ∉ F → e ∈ T) {D : ℝ} (hc : (T.card:ℝ) ≤ D) (hd : 1 ≤ D) :
    E.expense F J ≤ D^2 * ∑ e ∈ T, E.expense F (insert e F) := by
  have hi (e) := (E.cost_unit (Finset.subset_insert e F)).int (μ := centers n)
  have hh := integral_mono ((E.cost_unit hf).int (μ := centers n))
    ((integrable_finsetSum T (fun e _ => hi e)).const_mul (D^2)) (E.cost_union hf ht hc hd)
  unfold expense
  rw [← Finset.sum_div,← mul_div_assoc,← integral_finsetSum _ (fun e _ => hi e),
    ← integral_const_mul]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

theorem EventList.remote_loss (J : Finset ι) (e : ι) (s : Space n) :
    let F := E.remote (E.site e) J
    E.chance J s * E.drop J (insert e J) s ≤ E.chance F s * E.miss e s := by
  intro F
  have hs : E.accepted J s \ E.accepted (insert e J) s ⊆ E.denied e s ∩ E.accepted F s := by
    rw [E.single_cut]
    intro z hz
    exact ⟨by by_contra h; exact hz.2 ⟨hz.1,h⟩,E.accepted_anti (Finset.filter_subset _ _) s hz.1⟩
  have hm : MeasurableSet (E.denied e s) := (E.denied_joint e).preimage measurable_prodMk_left
  rw [E.drop_identity (Finset.subset_insert _ _),E.difference (Finset.subset_insert _ _),mul_comm]
  exact (measureReal_mono hs).trans_eq (uses_independent (E.denied_uses e s)
    (E.accepted_uses F s) (E.remote_sites _ _) hm (E.accepted_meas _ _) Face.marginal)

theorem EventList.drop_step (J : Finset ι) (e : ι) {η : ℝ} (he : 0 < η) (s : Space n) :
    let F := E.remote (E.site e) J
    E.dropCost J (insert e J) s ≤ (4+4/η)*(E.chance F s * E.miss e s ^ (3/2:ℝ)) +
      η * E.dropCost F J s := by
  intro F
  have hf : F ⊆ J := Finset.filter_subset _ _
  have h₀ := (E.chance_unit F).lo s
  have h₁ := (E.chance_unit J).lo s
  have hu := (E.miss_unit e).lo s
  have hk := E.chance_anti hf s
  rcases h₁.eq_or_lt with h|h
  · rw [dropCost,← h,zero_mul]
    exact add_nonneg (by positivity) (mul_nonneg he.le ((E.cost_unit hf).lo s))
  have hp := h.trans_le hk
  have ht := E.drop_unit (Finset.subset_insert e J)
  have hl : E.chance J s/E.chance F s * E.drop J (insert e J) s ≤ E.miss e s := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (E.miss e s)]
    exact E.remote_loss J e s
  have hd := frac_power_le (div_pos h hp) ((div_le_one hp).mpr hk) hu
    (ht.lo s) (ht.hi s) hl he
  have ha := mul_le_mul_of_nonneg_left hd h₀
  rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'] at ha
  unfold dropCost
  rw [show E.drop F J s = 1-E.chance J s / E.chance F s from rfl]
  linarith only [ha]

def EventList.rawMoment (e : ι) :=
  ∫ s, E.miss e s ^ (3/2:ℝ) ∂centers n

omit [DecidableEq ι] in
theorem EventList.moment_free (J : Finset ι) (e : ι) :
    let F := E.remote (E.site e) J
    (∫ s, E.chance F s * E.miss e s ^ (3/2:ℝ) ∂centers n) = (E.mass F)^2 * E.rawMoment e := by
  intro F
  have hr : Reads (E.site e) (fun s => E.miss e s ^ (3/2:ℝ)) :=
    fun x y h => congrArg (fun t => t ^ (3/2:ℝ)) (E.miss_reads e x y h)
  rw [← E.chance_total F]
  exact reads_product (E.chance_reads F) hr (E.remote_sites (E.site e) J).symm
    (E.chance_unit _).meas ((E.miss_unit _).meas.pow_const _) triangular

variable {E} [Fintype ι]

theorem SparseRegime.expense_step (h : SparseRegime E k b) (J : Finset ι)
    (e : ι) {η : ℝ} (he : 0 < η) :
    let F := E.remote (E.site e) J
    E.expense J (insert e J) ≤ 4*((4+4/η)*E.rawMoment e + η*E.expense F J) := by
  intro F
  have hf : F ⊆ J := Finset.filter_subset _ _
  have hh : E.mass F ≤ 2*E.mass J :=
    h.remote_le (S := E.site e) (fun f _ hx => (E.mem_adj e f).mpr hx)
      ((h.touch e).trans (by norm_num))
  have hm := (E.chance_unit F).mul ((E.miss_unit e).rpow (by norm_num : (0:ℝ) ≤ 3/2))
  have ht := E.cost_unit hf
  have hi := (hm.int (μ := centers n)).const_mul (4+4/η)
  have hj := (ht.int (μ := centers n)).const_mul η
  have ha : (∫ s, E.dropCost J (insert e J) s ∂centers n) ≤
      ∫ s, (4+4/η)*(E.chance F s * E.miss e s^(3/2:ℝ)) + η*E.dropCost F J s ∂centers n :=
    integral_mono (E.cost_unit (Finset.subset_insert _ _)).int (hi.add hj) (E.drop_step J e he)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,
      show (∫ s, E.chance F s * E.miss e s^(3/2:ℝ) ∂centers n) = _ from E.moment_free J e] at ha
  have hp := h.mass J
  have hp' := h.mass F
  have hz : 0 ≤ E.rawMoment e :=
    integral_nonneg fun s => Real.rpow_nonneg ((E.miss_unit e).lo s) _
  have hx : 0 ≤ (4+4/η)*E.rawMoment e + η*E.expense F J :=
    add_nonneg (by positivity) (mul_nonneg he.le (E.expense_nonneg hf))
  change (∫ s, E.dropCost J (insert e J) s ∂centers n)/E.mass J^2 ≤ _
  rw [div_le_iff₀ (by positivity)]
  have hu : (∫ s, E.dropCost F J s ∂centers n) = E.expense F J * E.mass F ^ 2 :=
    (div_mul_cancel₀ _ (pow_pos hp' _).ne').symm
  rw [hu] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le hh 2) hx]

end Midpoint
