-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.TruncatedSlice

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {t : Space n}

theorem truncated_retention (hK : Inside K) (ht : QuartileBox K t) (i j : Fin n)
    (s : ℝ) {x : Space n} (hx : x ∈ truncated K t i s) :
    1 - retention (truncated K t i s) j x ≤
      (1-t j) + |B K j (Function.update x i s) - t j| := by
  by_cases hj : j = i
  · subst j
    have h : lineSet (truncated K t i s) i x = univ := by
      apply eq_univ_of_forall
      intro v
      refine ⟨by simpa using hx.1,fun k hk => ?_⟩
      simpa [hk] using hx.2 k hk
    rw [retention,h,probReal_univ,sub_self]
    exact add_nonneg (sub_nonneg.mpr (ht.range i).2) (abs_nonneg _)
  have he : lineSet (truncated K t i s) j x =
      lineSet K j (Function.update x i s) ∩ Icc (-t j) (t j) := by
    ext v
    change (Function.update (Function.update x j v) i s ∈ K ∧
      ∀ k, k ≠ i → |Function.update x j v k| ≤ t k) ↔
      Function.update (Function.update x i s) j v ∈ K ∧ v ∈ Icc (-t j) (t j)
    rw [Function.update_comm hj]
    refine and_congr_right fun _ => ⟨fun h => ?_,fun h k hk => ?_⟩
    · simpa [abs_le] using h j hj
    · by_cases he : k = j
      · simpa [he] using (show |v| ≤ t j from abs_le.mpr h)
      simpa [he] using hx.2 k hk
  rw [retention,he,line_retention_cut hK j ⟨by linarith [(ht.range j).1],(ht.range j).2⟩]
  rcases le_total (B K j (Function.update x i s)) (t j) with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith
  rw [min_eq_right h]
  exact le_add_of_nonneg_right (abs_nonneg _)

theorem updated_L2 (hK : Inside K) (t : Space n) (i : Fin n) (s : ℝ) :
    MemLp (fun x => deviation K t (Function.update x i s)) 2 (Face.μ n) := by
  have hm : Measurable (fun x : Space n => Function.update x i s) := by fun_prop
  exact (deviation_L2 hK t (ν := (Face.μ n).map (fun x => Function.update x i s))).comp_of_map hm.aemeasurable

theorem slice_deviation (hK : Inside K) (hc : contacts K) (ht : QuartileBox K t)
    (hR : 9/10 ≤ (Face.μ n).real (quartBox t)) (i : Fin n) {s : ℝ} (hs : s ∈ strip t i) :
    1/72 ≤ ∫ x in truncated K t i s, deviation K t (Function.update x i s) ∂Face.μ n := by
  let S := truncated K t i s
  have hm := truncated_meas hK t i s
  have hw : widthLoss t ≤ 1/9 := by
    nlinarith [box_volume_loss ht,widthLoss_nonneg ht]
  have hq : 1/2 ≤ (Face.μ n).real S := truncated_lower hK hc ht hR i hs
  have hq' : (Face.μ n).real S ≤ 3/4 := truncated_upper hK ht i hs
  have h₀ : 1/8 ≤ (Face.μ n).real S * (1 - (Face.μ n).real S) := by
    nlinarith
  have hi (j : Fin n) : Integrable (fun x => 1 - retention S j x) (Face.μ n) := by
    refine bound_int (measurable_const.sub (retention_meas hm j)) (C := 1) ?_
    intro x
    obtain ⟨h₁,h₂⟩ := retention_range S j x
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hf := (updated_L2 hK t i s).integrable one_le_two
  have h' : 1/8 ≤ ∫ x in S, widthLoss t + deviation K t (Function.update x i s) ∂Face.μ n := by
    refine (h₀.trans (resampling_charge hm)).trans ?_
    rw [← integral_finsetSum _ (fun j _ => (hi j).integrableOn)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun j _ => (hi j).integrableOn))
      ((integrable_const _).add hf.integrableOn) hm ?_
    intro x hx
    change (∑ j, (1-retention S j x)) ≤ widthLoss t + deviation K t (Function.update x i s)
    rw [widthLoss,deviation,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => truncated_retention hK ht i j s hx
  rw [integral_add (integrable_const _) hf.integrableOn,setIntegral_const,smul_eq_mul] at h'
  have hc' : (Face.μ n).real S * widthLoss t ≤ widthLoss t :=
    mul_le_of_le_one_left (widthLoss_nonneg ht) measureReal_le_one
  change 1/72 ≤ ∫ x in S, deviation K t (Function.update x i s) ∂Face.μ n
  linarith

theorem slice_energy (hK : Inside K) (hc : contacts K) (ht : QuartileBox K t)
    (hR : 9/10 ≤ (Face.μ n).real (quartBox t)) (i : Fin n) {s : ℝ} (hs : s ∈ strip t i) :
    (1/72:ℝ)^2 ≤ ∫ x in truncated K t i s, (deviation K t (Function.update x i s))^2 ∂Face.μ n := by
  have hm := truncated_meas hK t i s
  have h := mean_sq_le ((updated_L2 hK t i s).indicator hm.nullMeasurableSet)
  rw [integral_indicator hm] at h
  refine (pow_le_pow_left₀ (by norm_num) (slice_deviation hK hc ht hR i hs) 2).trans (h.trans ?_)
  rw [← integral_indicator hm]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ truncated K t i s <;> simp [hx]

end Midpoint
