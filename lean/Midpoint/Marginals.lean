-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Rectangle

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ}

/-- Keep coordinates with index below k, and copy the rest from y. -/
def splice (k : ℕ) (x y : Space n) : Space n := fun j => if j.val < k then x j else y j

@[fun_prop] theorem splice_smooth (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Space n × Space n => splice k p.1 p.2) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j.val < k
  · simp only [splice,ite_eq_left hj]; fun_prop
  · simp only [splice,ite_eq_right hj]; fun_prop

@[fun_prop] theorem splice_cont (k : ℕ) :
    Continuous (fun p : Space n × Space n => splice k p.1 p.2) :=
  (splice_smooth k).continuous

theorem splice_next (i : Fin n) (x y : Space n) (u : ℝ) :
    splice (i.val+1) (Function.update x i u) y = splice i.val x (Function.update y i u) := by
  ext j
  rcases lt_trichotomy j.val i.val with hj | hj | hj
  · have hne : j ≠ i := by omega
    simp [splice,hne,hj,show j.val < i.val+1 by omega]
  · obtain rfl := Fin.ext hj
    simp [splice]
  · simp [splice,show ¬ j.val < i.val by omega,show ¬ j.val < i.val+1 by omega,
      show j ≠ i by omega]

theorem splice_update (k : ℕ) (i : Fin n) (h : k ≤ i.val) (x y : Space n) (u : ℝ) :
    splice k (Function.update x i u) y = splice k x y := by
  ext j
  by_cases hj : j = i
  · simp [splice,hj,not_lt.mpr h]
  simp [splice,hj]

def Rect.marginal (R : Rect n) (q : Density n) (k : ℕ) (x : Space n) :=
  ∫ y, q (splice k x y) ∂R.μ

theorem Rect.marginal_zero (R : Rect n) (q : Density n) (x : Space n) :
    R.marginal q 0 x = ∫ y, q y ∂R.μ := by
  have he (y : Space n) : splice 0 x y = y := by ext; simp [splice]
  simp [Rect.marginal,he]

theorem Rect.marginal_full (R : Rect n) (q : Density n) (x : Space n) :
    R.marginal q n x = q x := by
  have he (y : Space n) : splice n x y = x := by ext; simp [splice]
  simp [Rect.marginal,he]

theorem Rect.marginal_update (R : Rect n) (q : Density n) (k : ℕ) (i : Fin n)
    (h : k ≤ i.val) (x : Space n) (u : ℝ) :
    R.marginal q k (Function.update x i u) = R.marginal q k x := by
  simp only [Rect.marginal,splice_update k i h]

theorem Rect.marginal_smooth (R : Rect n) {q : Density n} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (R.marginal q k) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fun x y => q (splice k x y))) :=
    hq.comp (splice_smooth k)
  have hi := h.parametric_integral (μ := R.μ) (isCompact_Icc (a := R.lo) (b := R.hi))
    (Subset.rfl) (measure_ne_top _ _)
  rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂R.μ, x ∈ Icc R.lo R.hi from R.ae)] at hi
  exact hi

theorem Rect.marginal_pos (R : Rect n) {q : Density n} (hq : Continuous q)
    (hp : ∀ x, 0 < q x) (k : ℕ) (x : Space n) : 0 < R.marginal q k x := by
  have hc : Continuous (fun y => q (splice k x y)) :=
    hq.comp ((splice_cont k).comp (continuous_const.prodMk continuous_id))
  rw [Rect.marginal,integral_pos_iff_support_of_nonneg (fun _ => (hp _).le) (R.integrable hc)]
  have he : Function.support (fun y => q (splice k x y)) = univ :=
    eq_univ_of_forall fun _ => (hp _).ne'
  rw [he,measure_univ]
  exact zero_lt_one

theorem Rect.marginal_next (R : Rect n) {q : Density n} (hq : Continuous q)
    (i : Fin n) (x : Space n) :
    (∫ u, R.marginal q (i.val+1) (Function.update x i u) ∂R.ν i) = R.marginal q i.val x := by
  let f := fun y => q (splice i.val x y)
  have hf : Continuous f :=
    hq.comp ((splice_cont i.val).comp (continuous_const.prodMk continuous_id))
  have hp := R.resample i
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr (R.integrable hf)
  unfold Rect.marginal
  simp_rw [splice_next]
  exact (integral_prod_symm _ hi).symm.trans (transfer hp hf.measurable)

theorem Rect.marginal_integral (R : Rect n) {q : Density n} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : ℕ) (hk : k ≤ n) {S : Set (Space n)} (hm : MeasurableSet S)
    (hs : ∀ (i : Fin n), k ≤ i.val → ∀ x t, Function.update x i t ∈ S ↔ x ∈ S) :
    (∫ x in S, q x ∂R.μ) = ∫ x in S, R.marginal q k x ∂R.μ := by
  induction hk using Nat.decreasingInduction with
  | self => simp only [Rect.marginal_full]
  | @of_succ k h ih =>
    let i : Fin n := ⟨k,h⟩
    have hc := (R.marginal_smooth hq (k+1)).continuous
    rw [ih (fun j hj => hs j (by omega)),← integral_indicator hm,
      ← R.average i (hc.measurable.indicator hm) ((R.integrable hc).indicator hm),
      ← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ S
    · simp_rw [indicator_of_mem hx, indicator_of_mem ((hs i le_rfl x _).mpr hx)]
      exact R.marginal_next hq.continuous i x
    simp_rw [indicator_of_notMem hx,indicator_of_notMem (mt (hs i le_rfl x _).mp hx)]
    exact integral_zero _ _

theorem Rect.marginal_mass (R : Rect n) {q : Density n} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (k : ℕ) (hk : k ≤ n) :
    (∫ x, R.marginal q k x ∂R.μ) = ∫ x, q x ∂R.μ := by
  simpa using (R.marginal_integral hq k hk MeasurableSet.univ (by simp)).symm

end Midpoint
