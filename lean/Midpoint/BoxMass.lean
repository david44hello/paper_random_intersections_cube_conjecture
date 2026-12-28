-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.Deviation

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {t : Space n}

def quartBox (t : Space n) : Set (Space n) := {x | ∀ i, |x i| ≤ t i}

theorem quartBox_pi (t : Space n) :
    quartBox t = univ.pi fun i => Icc (-t i) (t i) := by
  ext x
  simp only [quartBox,mem_ofPred_eq,Set.mem_pi,mem_univ,forall_true_left,mem_Icc,abs_le]

theorem quartBox_meas (t : Space n) : MeasurableSet (quartBox t) := by
  rw [quartBox_pi]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem box_volume (ht : QuartileBox K t) :
    (Face.μ n).real (quartBox t) = ∏ i, t i := by
  rw [quartBox_pi,Face.μ,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact mass_radius ⟨by linarith [(ht.range i).1],(ht.range i).2⟩

theorem line_retention_cut (hK : Inside K) (i : Fin n) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1)
    (x : Space n) :
    Face.marginal.real (lineSet K i x ∩ Icc (-r) r) = min (B K i x) r := by
  obtain ⟨hb,h⟩ := hK.shape i x
  rcases h with ⟨h,h'⟩ | h
  · simp [h,h',min_eq_left hr.1]
  rw [h,Icc_inter_Icc,show max (-B K i x) (-r) = -min (B K i x) r by
    rcases le_total (B K i x) r with h | h
    · rw [min_eq_left h,max_eq_left (neg_le_neg h)]
    · rw [min_eq_right h,max_eq_right (neg_le_neg h)]]
  exact mass_radius ⟨le_min hb.1 hr.1,(min_le_right _ _).trans hr.2⟩

theorem outside_line (hK : Inside K) (ht : QuartileBox K t) (i : Fin n) :
    (Face.μ n).real {x ∈ K | t i < |x i|} ≤
      2 * ∫ x in K, |B K i x - t i| ∂Face.μ n := by
  let S := {x ∈ K | t i < |x i|}
  have hm : MeasurableSet S := hK.body.compact.measurableSet.inter
    (measurableSet_lt measurable_const (measurable_pi_apply i).abs)
  have hline (x : Space n) : retention S i x = B K i x - min (B K i x) (t i) := by
    have he : lineSet S i x = lineSet K i x \ (lineSet K i x ∩ Icc (-t i) (t i)) := by
      ext u
      simp [lineSet,S,← abs_le]
    have hm' : MeasurableSet (lineSet K i x) := hK.body.compact.measurableSet.preimage (by fun_prop)
    rw [retention,he,measureReal_sdiff inter_subset_left (hm'.inter measurableSet_Icc),
      line_retention_cut hK i ⟨by linarith [(ht.range i).1],(ht.range i).2⟩]
    exact congrArg (· - min (B K i x) (t i)) (congrFun (retention_inside hK i) x)
  have he := average_line hm i (f := fun _ => 1) measurable_const (integrable_const _) (fun _ _ => rfl)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  change (Face.μ n).real S ≤ _
  rw [he,average_line hK.body.compact.measurableSet i (f := fun x => |B K i x - t i|)
    ((B_meas hK.body i).sub measurable_const).abs (outside_cost hK i t).2
    (fun x v => by rw [B_update]),retention_inside hK,← integral_const_mul]
  have hj : Integrable (fun x => B K i x * |B K i x - t i|) (Face.μ n) :=
    (B_L2 hK i).integrable_mul (((B_L2 hK i).sub (memLp_const (t i))).norm)
  apply integral_mono_of_nonneg (ae_of_all _ fun x => (retention_range S i x).1) (hj.const_mul _)
  filter_upwards with x
  rw [hline]
  rcases le_total (B K i x) (t i) with h | h
  · rw [min_eq_left h,sub_self]
    exact mul_nonneg (by norm_num) (mul_nonneg (hK.range i x).1 (abs_nonneg _))
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [(ht.range i).1]

theorem mass_box_lower (hK : Inside K) (ht : QuartileBox K t) :
    1 - loss K - 6 * Real.sqrt (n * V K) ≤ (Face.μ n).real (quartBox t) := by
  have hsub : K \ quartBox t ⊆ ⋃ i, {x ∈ K | t i < |x i|} := by
    rintro x ⟨hx,hout⟩
    simp only [quartBox,mem_ofPred_eq,not_forall,not_le] at hout
    obtain ⟨i,hi⟩ := hout
    exact mem_iUnion.mpr ⟨i,hx,hi⟩
  have h₁ : (Face.μ n).real (K \ quartBox t) ≤ 2 * ∫ x in K, deviation K t x ∂Face.μ n := by
    refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
    unfold deviation
    rw [integral_finsetSum _ (fun i _ => (outside_cost hK i t).2.integrableOn),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => outside_line hK ht i
  rw [int_on_body hK.body hK.sub] at h₁
  have h₂ := measureReal_inter_add_sdiff (μ := Face.μ n) (s := K) (quartBox_meas t)
  rw [mass_loss hK.body hK.sub] at h₂
  have h₃ : (Face.μ n).real (K ∩ quartBox t) ≤ (Face.μ n).real (quartBox t) :=
    measureReal_mono inter_subset_right
  have h₄ := mul_le_of_le_one_left
    (show 0 ≤ ∫ x, deviation K t x ∂uniform K from integral_nonneg (deviation_nonneg K t))
    (sub_le_self 1 (loss_nonneg hK.sub))
  linarith [mean_deviation hK ht]

theorem box_volume_loss (ht : QuartileBox K t) :
    (Face.μ n).real (quartBox t) * (1 + widthLoss t) ≤ 1 := by
  rw [box_volume ht,widthLoss]
  suffices h : ∀ S : Finset (Fin n), (∏ i ∈ S, t i) * (1 + ∑ i ∈ S, (1-t i)) ≤ 1
    from h _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    have h₁ : 0 ≤ ∑ i ∈ S, (1-t i) := Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr (ht.range i).2
    have h₂ : 0 ≤ ∏ i ∈ S, t i := Finset.prod_nonneg fun i _ => by linarith [(ht.range i).1]
    have h₃ := mul_nonneg (sub_nonneg.mpr (ht.range a).2) h₁
    have h₄ : t a * (1 + (1-t a + ∑ i ∈ S, (1-t i))) ≤
        (1 + ∑ i ∈ S, (1-t i)) := by nlinarith [sq_nonneg (1 - t a)]
    exact le_trans (by convert mul_le_mul_of_nonneg_left h₄ h₂ using 1; ring) ih

end Midpoint
