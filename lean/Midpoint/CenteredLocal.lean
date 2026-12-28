-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FirstFailure

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] {E : EventList n ι} {f : Density n} {C : ℝ}

theorem integral_free (E : EventList n ι) {S : Finset (Fin n)}
    (hm : Measurable f) (hf : Reads S f) :
    (∫ x in E.pass (E.off S), f x ∂Face.μ n) = (∫ x, f x ∂Face.μ n)*E.mass (E.off S) := by
  have hd : Disjoint S (E.coords (E.off S)) := E.remote_sites _ _
  have hs := E.pass_meas (E.off S)
  have h := reads_product hf (E.pass_uses _).indicator hd hm (measurable_one.indicator hs) Face.marginal
  have he (x) : f x * (E.pass (E.off S)).indicator (1 : Density n) x =
      (E.pass (E.off S)).indicator f x := by
    by_cases hx : x ∈ E.pass (E.off S) <;> simp [hx]
  simp_rw [he] at h
  rw [integral_indicator_one hs,integral_indicator hs] at h
  exact h

theorem integral_isolated (E : EventList n ι) {i : Fin n} {e : ι}
    (he : e ∈ E.through i) (hm : Measurable f) (hf : Reads {i} f) :
    (∫ x in E.isolated e, f x ∂Face.μ n) =
      (∫ x in E.fail e, f x ∂Face.μ n)*E.mass (E.off (E.site e)) := by
  have hl : Reads (E.site e) ((E.fail e).indicator f) := by
    intro x y hxy
    have ht := E.uses e x y hxy
    have hx := hf x y fun j hj => hxy j ((Finset.singleton_subset_iff.mpr
      ((E.mem_through i e).mp he)) hj)
    by_cases h : x ∈ E.fail e
    · rw [indicator_of_mem h,indicator_of_mem (ht.mp h),hx]
    rw [indicator_of_notMem h,indicator_of_notMem (mt ht.mpr h)]
  have h := integral_free E (hm.indicator (E.measurable e)) hl
  rw [setIntegral_indicator (E.measurable e),integral_indicator (E.measurable e),inter_comm] at h
  exact h

theorem centered_partition (E : EventList n ι) {i : Fin n} (hm : Measurable f) (hi : Integrable f (Face.μ n))
    (hf : Reads {i} f) (hz : (∫ x, f x ∂Face.μ n) = 0) :
    -(∫ x in E.whole, f x ∂Face.μ n) =
    ∑ e ∈ E.through i, ∫ x in E.picked i e, f x ∂Face.μ n := by
  have he := congrArg (fun g : Density n => ∫ x, g x ∂Face.μ n)
    (funext (E.picked_partition i f))
  have hp : MeasurableSet E.whole := E.pass_meas _
  rw [integral_sub (hi.indicator (E.pass_meas _)) (hi.indicator hp),
    integral_finsetSum _ (fun e _ => hi.indicator (E.picked_meas i e)),
    integral_indicator (E.pass_meas _),integral_indicator hp,integral_free E hm hf,hz,
    zero_mul,zero_sub] at he
  exact he.trans (Finset.sum_congr rfl fun e _ => integral_indicator (E.picked_meas i e))

theorem event_test_bound {A : Set (Space n)}
    (hf : ∀ᵐ x ∂Face.μ n, |f x| ≤ C) :
    |∫ x in A, f x ∂Face.μ n| ≤ C * (Face.μ n).real A := by
  rw [← Real.norm_eq_abs]
  simpa only [Measure.real,Measure.restrict_apply_univ] using norm_integral_le_of_norm_le_const (μ := (Face.μ n).restrict A) (f := f) (C := C)
    (ae_restrict_of_ae (hf.mono fun _ h => by simpa only [Real.norm_eq_abs] using h))

variable [DecidableEq ι]

theorem SparseRegime.local_error (h : SparseRegime E k b) {i : Fin n} {e : ι}
    (he : e ∈ E.through i) (hc : 0 ≤ C) (hm : Measurable f) (hf : Reads {i} f)
    (hb : ∀ᵐ x ∂Face.μ n, |f x| ≤ C) :
    |(∫ x in E.picked i e, f x ∂Face.μ n) -
      (∫ x in E.fail e, f x ∂Face.μ n)*E.mass Finset.univ| ≤
    C * (2*E.pairCost e + 4*E.prob e*(∑ j ∈ E.adj e, E.prob j))*E.mass Finset.univ := by
  let S := E.isolated e
  let T := E.picked i e
  let d := E.mass Finset.univ
  let r := E.mass (E.off (E.site e))
  let u := ∫ x in E.fail e, f x ∂Face.μ n
  have h₀ : 0 ≤ r-d := sub_nonneg.mpr (E.mass_anti (Finset.subset_univ _))
  have ht : r-d ≤ 4*(∑ j ∈ E.adj e, E.prob j)*d :=
    h.remote_diff (J := Finset.univ) (S := E.site e)
      (fun j _ hj => (E.mem_adj e j).mpr hj) ((h.touch e).trans (by norm_num))
  have hi : Integrable f (Face.μ n) := Integrable.of_bound hm.aestronglyMeasurable C
    (hb.mono fun _ hx => by rwa [Real.norm_eq_abs])
  have h₁ : |∫ x in S \ T, f x ∂Face.μ n| ≤ C*(E.pairCost e*(2*d)) :=
    (event_test_bound hb).trans (mul_le_mul_of_nonneg_left (h.missed_bound he) hc)
  rw [setIntegral_sdiff (E.picked_meas i e) hi.integrableOn (E.picked_subset he),
    integral_isolated E he hm hf,abs_sub_comm] at h₁
  have h₂ : |u*r-u*d| ≤ C*E.prob e * (4*(∑ j ∈ E.adj e, E.prob j)*d) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg h₀]
    exact mul_le_mul (event_test_bound hb) ht h₀ (mul_nonneg hc (E.prob_nonneg e))
  refine (abs_sub_le _ (u*r) _).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by unfold d; ring)

def localCost (E : EventList n ι) (e : ι) :=
  2*E.pairCost e + 4*E.prob e*(∑ j ∈ E.adj e, E.prob j)

theorem localCost_nonneg (E : EventList n ι) (e : ι) : 0 ≤ localCost E e :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => measureReal_nonneg))
    (mul_nonneg (mul_nonneg (by norm_num) (E.prob_nonneg _))
      (Finset.sum_nonneg fun _ _ => E.prob_nonneg _))

theorem SparseRegime.single_centered (h : SparseRegime E k b) {i : Fin n} (hc : 0 ≤ C)
    (hm : Measurable f) (hf : Reads {i} f) (hz : (∫ x, f x ∂Face.μ n) = 0)
    (hb : ∀ᵐ x ∂Face.μ n, |f x| ≤ C) :
    (∑ e ∈ E.through i, ∫ x in E.fail e, f x ∂Face.μ n) - C*(∑ e ∈ E.through i, localCost E e) ≤
      -(∫ x in E.whole, f x ∂Face.μ n)/E.mass Finset.univ := by
  have hi : Integrable f (Face.μ n) := Integrable.of_bound hm.aestronglyMeasurable C
    (hb.mono fun _ hx => by rwa [Real.norm_eq_abs])
  rw [le_div_iff₀ (h.mass _),centered_partition E hm hi hf hz,Finset.mul_sum,
    ← Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have he' := (abs_le.mp (h.local_error he hc hm hf hb)).1
  unfold localCost
  linarith only [he']

theorem SparseRegime.centered_sum (h : SparseRegime E k b) {F : Fin n → Density n}
    (hc : 0 ≤ C) (hm : ∀ i, Measurable (F i)) (hf : ∀ i, Reads {i} (F i))
    (hz : ∀ i, (∫ x, F i x ∂Face.μ n) = 0)
    (hb : ∀ i, ∀ᵐ x ∂Face.μ n, |F i x| ≤ C) :
    (∑ e, ∑ i ∈ E.site e, ∫ x in E.fail e, F i x ∂Face.μ n) -
        C*k*(2*(∑ e, E.pairCost e) + 4*((k*b:ℕ):ℝ)*(∑ e, (E.prob e)^2)) ≤
      -(∫ x in E.whole, ∑ i, F i x ∂Face.μ n)/E.mass Finset.univ := by
  have hi (i) : Integrable (F i) (Face.μ n) :=
    Integrable.of_bound (hm i).aestronglyMeasurable C ((hb i).mono fun _ hx =>
      by rwa [Real.norm_eq_abs])
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.single_centered hc (hm i) (hf i) (hz i) (hb i)
  rw [Finset.sum_sub_distrib,degree_count_sum E,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _ => (hi i).integrableOn)] at he
  refine le_trans (sub_le_sub le_rfl ?_) he
  rw [mul_assoc C]
  refine mul_le_mul_of_nonneg_left ((h.toDegree.sum_through (localCost_nonneg E)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) hc
  simp only [localCost,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  linarith only [h.toDegree.sum_product E.prob]

end Midpoint
