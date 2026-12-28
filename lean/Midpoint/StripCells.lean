-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.SliceCharge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Function
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {t : Space n}

def stripCell (K : Set (Space n)) (t : Space n) (i : Fin n) : Set (Space n) :=
  {x ∈ K | x i ∈ strip t i ∧ ∀ j, j ≠ i → |x j| ≤ t j}

theorem cell_meas (hK : Inside K) (t : Space n) (i : Fin n) :
    MeasurableSet (stripCell K t i) := by
  have he : stripCell K t i = K ∩ ((fun x : Space n => x i) ⁻¹' strip t i ∩
      ⋂ j, ⋂ _ : j ≠ i, {x | |x j| ≤ t j}) := by
    ext x; simp [stripCell]; tauto
  rw [he]
  exact hK.body.compact.measurableSet.inter ((measurableSet_Ioc.preimage
    (measurable_pi_apply i)).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply j).abs measurable_const))

theorem cells_disjoint (K : Set (Space n)) (t : Space n) :
    Pairwise (Disjoint on stripCell K t) := by
  intro i j hij
  exact disjoint_left.mpr fun x hx hy =>
    hx.2.1.1.not_ge ((le_abs_self _).trans (hy.2.2 i hij))

theorem strip_mass (ht : QuartileBox K t) (i : Fin n) :
    Face.marginal.real (strip t i) = (1-t i)/(16*n) := by
  obtain ⟨h₀,h₁⟩ := strip_bounds ht i
  have hsub : strip t i ⊆ Icc (-1) 1 :=
    fun _ hx => ⟨by linarith [hx.1,(ht.range i).1],hx.2.trans h₁⟩
  rw [Face.marginal,Measure.real,smul_apply,Measure.restrict_apply (show MeasurableSet (strip t i) from measurableSet_Ioc),
    inter_eq_left.mpr hsub,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,strip,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),cap]
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  field_simp
  ring

theorem cell_energy (hK : Inside K) (hc : contacts K) (ht : QuartileBox K t)
    (hR : 9/10 ≤ (Face.μ n).real (quartBox t)) (i : Fin n) :
    (1/72:ℝ)^2 * ((1-t i)/(16*n)) ≤ ∫ x in stripCell K t i, (deviation K t x)^2 ∂Face.μ n := by
  let g := (stripCell K t i).indicator (fun x => (deviation K t x)^2)
  let p := fun q : Space n × ℝ => Function.update q.1 i q.2
  have hm := cell_meas hK t i
  have hg : Measurable g := ((deviation_meas hK t).pow_const 2).indicator hm
  have hi : Integrable g (Face.μ n) := (deviation_L2 hK t).integrable_sq.indicator hm
  have hp : MeasurePreserving p ((Face.μ n).prod Face.marginal) (Face.μ n) :=
    refresh_preserving i
  have hj := (hp.integrable_comp hg.aestronglyMeasurable).mpr hi
  rw [← integral_indicator hm]
  change _ ≤ ∫ x, g x ∂Face.μ n
  rw [← transfer hp hg]
  refine le_trans ?_ (integral_prod_symm _ hj).symm.le
  rw [← strip_mass ht i,mul_comm,← smul_eq_mul,← integral_indicator_const _
    (show MeasurableSet (strip t i) from measurableSet_Ioc)]
  refine integral_mono ((integrable_const _).indicator measurableSet_Ioc)
    hj.integral_prod_right ?_
  intro s
  by_cases hs : s ∈ strip t i
  · rw [indicator_of_mem hs]
    have he : (fun x => (g ∘ p) (x,s)) = (truncated K t i s).indicator
        (fun x => (deviation K t (Function.update x i s))^2) := by
      ext x
      have iff : Function.update x i s ∈ stripCell K t i ↔ x ∈ truncated K t i s := by
        simp [stripCell,truncated,hs]
        exact fun _ => forall_congr' fun j => forall_congr' fun h =>
          by simp [show j ≠ i from h]
      by_cases hx : x ∈ truncated K t i s
      · simp [g,p,hx,iff.mpr hx]
      · simp [g,p,hx,mt iff.mp hx]
    change (1/72:ℝ)^2 ≤ ∫ x, (g ∘ p) (x,s) ∂Face.μ n
    rw [he,integral_indicator (truncated_meas hK t i s)]
    exact slice_energy hK hc ht hR i hs
  · rw [indicator_of_notMem hs]
    exact integral_nonneg fun x => indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem disjoint_energy (hK : Inside K) (hc : contacts K) (ht : QuartileBox K t)
    (hR : 9/10 ≤ (Face.μ n).real (quartBox t)) :
    (1/72:ℝ)^2 * (widthLoss t / (16*n)) ≤ (n:ℝ) * (9 * V K) := by
  have hi : Integrable (fun x => (deviation K t x)^2) (Face.μ n) :=
    (deviation_L2 hK t).integrable_sq
  rw [widthLoss,Finset.sum_div,Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => cell_energy hK hc ht hR i).trans ?_
  rw [← integral_iUnion_fintype (cell_meas hK t) (cells_disjoint K t) (fun _ => hi.integrableOn)]
  have hsub : (⋃ i, stripCell K t i) ⊆ K := iUnion_subset fun _ _ hx => hx.1
  refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hx => hsub hx)).trans ?_
  rw [int_on_body hK.body hK.sub]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _)
    (sub_le_self 1 (loss_nonneg hK.sub))).trans (deviation_sq_bound hK ht)

end Midpoint
