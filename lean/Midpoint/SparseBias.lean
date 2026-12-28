-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseFiber

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] {E : EventList n ι} {A : Set (Space n)}

theorem centeredScore_bias (hA : MeasurableSet A) :
    |∫ z, centeredScore A z ∂(Face.μ n).prod (Face.μ n)| ≤
      2 * ∑ i, biasMass A i ^ 2 := by
  let m := (Face.μ n).prod (Face.μ n)
  let g := fun z : Space n × Space n => centeredEvent A z.1 * centeredEvent A z.2
  let f := fun (i : Fin n) (z : Space n × Space n) => g z * scoreTerm (z.1 i) (z.2 i)
  have hg : Integrable g m := (centered_int hA).mul_prod (centered_int hA)
  have hi (i : Fin n) : Integrable (f i) m := by
    have h := scoreTerm_meas.comp
      (show Measurable (fun z : Space n × Space n => (z.1 i,z.2 i)) by fun_prop)
    exact hg.mul_bdd (c := 2) h.aestronglyMeasurable (ae_of_all _ fun _ => scoreTerm_abs _ _)
  have he : centeredScore A =ᵐ[m] fun z => (∑ i, f i z) - g z*2 := by
    filter_upwards [cube_pair_ae] with z hz
    have hh : pairScore z = (∑ i, scoreTerm (z.1 i) (z.2 i)) - 2 := pairScore_sum hz.1 hz.2
    simp only [centeredScore,f,g,hh,mul_sub,Finset.mul_sum]
  have h₀ : (∫ z, g z ∂m) = 0 := by
    unfold g m
    rw [integral_prod_mul,centered_zero hA,zero_mul]
  rw [integral_congr_ae he,integral_sub (integrable_finsetSum _ (fun i _ => hi i)) (hg.mul_const _),
    integral_mul_const,h₀,zero_mul,sub_zero,integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    two_coordinate_bound hA i scoreTerm_meas scoreTerm_abs
  rw [← Finset.mul_sum] at hh
  exact hh

theorem EventList.marginal_lower (E : EventList n ι) (hK : Body E.body) (i : Fin n) (t : ℝ) :
    E.mass Finset.univ - E.mass (E.off {i}) ≤ bias E.bodyᶜ i t := by
  let A := {x : Space n | Function.update x i t ∈ E.body}
  have hm : MeasurableSet A := hK.compact.measurableSet.preimage (by fun_prop : Measurable (fun x : Space n => Function.update x i t))
  have hu : A ⊆ E.pass (E.off {i}) := by
    intro x hx
    have h : Function.update x i t ∈ E.pass (E.off {i}) :=
      E.antitone (Finset.subset_univ _) hx.2
    apply (E.pass_uses (E.off {i}) _ _ ?_).mp h
    intro j hj
    exact Function.update_of_ne (show j ≠ i from fun he => E.free_coord i (he ▸ hj)) _ _
  have hh : (Face.μ n).real A ≤ E.mass (E.off {i}) := measureReal_mono hu
  change _ ≤ (Face.μ n).real Aᶜ - (Face.μ n).real E.bodyᶜ
  rw [measureReal_compl hm,measureReal_compl hK.compact.measurableSet,E.body_mass]
  linarith

theorem SparseRegime.bias_bound (h : SparseRegime E k b) (hK : Body E.body) (i : Fin n) :
    biasMass E.bodyᶜ i ≤ 8*E.mass Finset.univ*(∑ e ∈ E.through i, E.prob e) := by
  let u := E.mass (E.off {i})-E.mass Finset.univ
  have hp : 0 ≤ u := sub_nonneg.mpr (E.mass_anti (Finset.subset_univ _))
  have hv : u ≤ 4*(∑ e ∈ E.through i, E.prob e)*E.mass Finset.univ :=
    h.remote_diff (S := {i}) (J := Finset.univ)
      (fun e _ he => (E.mem_through i e).mpr (by simpa using he)) (h.line i)
  have hm := hK.compact.measurableSet.compl
  have hi := bias_int hm i
  have he : (∫ t, bias E.bodyᶜ i t ∂Face.marginal) = 0 := by
    unfold bias
    rw [integral_sub (chance_int hm i) (integrable_const _),chance_mean hm,
      integral_const,probReal_univ,one_smul,sub_self]
  have hh : biasMass E.bodyᶜ i ≤ ∫ t, bias E.bodyᶜ i t + 2*u ∂Face.marginal := by
    refine integral_mono hi.abs (hi.add (integrable_const _)) fun t => ?_
    change |bias E.bodyᶜ i t| ≤ bias E.bodyᶜ i t + 2*u
    have hl : -u ≤ bias E.bodyᶜ i t := by
      unfold u; rw [neg_sub]; exact E.marginal_lower hK i t
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [integral_add hi (integrable_const _),he,integral_const,probReal_univ,one_smul] at hh
  linarith only [hh,hv]

theorem SparseRegime.centered_error (h : SparseRegime E k b) (hK : Body E.body) :
    |∫ z, centeredScore E.bodyᶜ z ∂(Face.μ n).prod (Face.μ n)| ≤
      128*b*k*(E.mass Finset.univ)^2 * ∑ e, E.prob e ^ 2 := by
  have hm := hK.compact.measurableSet.compl
  have hi (i : Fin n) : biasMass E.bodyᶜ i ^ 2 ≤
      (8*E.mass Finset.univ)^2 * b * ∑ e ∈ E.through i, E.prob e ^ 2 := by
    have hh := pow_le_pow_left₀ (bias_bounds hm i).1 (h.bias_bound hK i) 2
    rw [mul_pow] at hh
    rw [mul_assoc ((8*E.mass Finset.univ)^2)]
    exact hh.trans (mul_le_mul_of_nonneg_left ((sq_sum_le_card_mul_sum_sq
      (s := E.through i) (f := E.prob)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h.count i)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _))
  refine (centeredScore_bias hm).trans ?_
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← Finset.mul_sum] at hl
  have he := h.toDegree.sum_through (f := fun e => E.prob e ^ 2) (fun _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left he (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end Midpoint
