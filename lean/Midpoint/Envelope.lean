-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CdfTransport
public import Midpoint.SmoothDensity
public import Midpoint.LogDensity
public import Midpoint.PairSymmetrize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint
variable {n : ℕ} {R : Rect n} {p q : Density n}

structure Carried (R : Rect n) (p : Density n) : Prop where
  cont : Continuous p
  compact : HasCompactSupport p
  nonneg : ∀ x, 0 ≤ p x
  total : (∫ x, p x) = 1
  inside : tsupport p ⊆ interior R.region

theorem Carried.prob (hp : Carried R p) : IsProbabilityMeasure (law p) :=
  law_isProbabilityMeasure hp.cont hp.compact hp.nonneg hp.total

theorem Carried.ae_interior (hp : Carried R p) : ∀ᵐ x ∂law p, x ∈ interior R.region :=
  law_ae_mem_of_tsupport_subset isOpen_interior.measurableSet hp.inside

theorem Carried.ae_mem (hp : Carried R p) : ∀ᵐ x ∂law p, x ∈ R.region :=
  hp.ae_interior.mono fun _ hx => interior_subset hx

theorem Carried.pos (hp : Carried R p) : ∀ᵐ x ∂law p, 0 < p x :=
  (entropy_log hp.cont hp.compact hp.nonneg).2.2

theorem Carried.off (hp : Carried R p) {x : Space n} (hx : x ∉ R.region) : p x = 0 := by
  by_contra h
  exact hx (interior_subset (hp.inside (subset_tsupport p h)))

theorem Carried.mass (hp : Carried R p) : R.mass p = 1 := by
  rw [Rect.mass,setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => hp.off hx),hp.total]

theorem Carried.integral (hp : Carried R p) (f : Density n) :
    (∫ x, f x ∂law p) = ∫ x in R.region, f x * p x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul hp.cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hp.off hx,mul_zero])]
  simp_rw [ENNReal.toReal_ofReal (hp.nonneg _),smul_eq_mul,mul_comm]

theorem smooth_envelope (hp : Carried R p) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Density n, SmoothPositive q ∧ (∀ x, p x ≤ q x) ∧
      1 ≤ R.mass q ∧ R.mass q ≤ 1+ε := by
  obtain ⟨q,hq,h⟩ := smooth_majorant hp.cont hp.nonneg (div_pos he R.size_pos)
  refine ⟨q,⟨hq,fun x => (h x).1⟩,fun x => (h x).2.1,?_,?_⟩
  · rw [← hp.mass]
    exact setIntegral_mono_on (hp.cont.continuousOn.integrableOn_compact isCompact_Icc)
      (hq.continuous.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun x _ => (h x).2.1)
  · calc
      _ ≤ ∫ x in R.region, p x + ε/R.size := by
        apply setIntegral_mono_on (hq.continuous.continuousOn.integrableOn_compact isCompact_Icc)
          ((hp.cont.add continuous_const).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
        exact fun x _ => (h x).2.2
      _ = _ := by
        have hi : IntegrableOn p R.region := hp.cont.continuousOn.integrableOn_compact isCompact_Icc
        have hm : volume R.region ≠ ∞ := (show IsCompact R.region from isCompact_Icc).measure_lt_top.ne
        rw [integral_add hi (integrableOn_const hm), R.integral (fun _ => ε/R.size),
          integral_const,probReal_univ,one_smul,mul_div_cancel₀ _ R.size_pos.ne']
        exact congrArg (· + ε) hp.mass

theorem envelope_pairing (hp : Carried R p) (hq : SmoothPositive q)
    (hqp : ∀ x, p x ≤ q x) {ε : ℝ} (hw : R.mass q ≤ 1+ε)
    {g : Density n} (hg : Integrable g (law p)) (i : Fin n) :
    (∫ x, R.coord q i x * g x ∂law p) ≤
      (∫ z, |g z.1 - g z.2| ∂(law p).prod (law p))/2 + (2*ε) * ∫ x, |g x| ∂law p := by
  have := hp.prob
  have hw' : 1 ≤ R.mass q := by
    rw [← hp.mass]
    exact setIntegral_mono_on (hp.cont.continuousOn.integrableOn_compact isCompact_Icc)
      (hq.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc)
      measurableSet_Icc (fun x _ => hqp x)
  let F := R.cdf q i
  have hF : Measurable F := (R.cdf_smooth hq i).continuous.measurable
  let S := fun x y => orderSign (F x) (F y)
  have hS : Measurable (Function.uncurry S) :=
    orderSign_meas (hF.comp measurable_fst) (hF.comp measurable_snd)
  refine centered_pair_bound (law p) hg (R.coord_smooth hq i).continuous.measurable
    (hp.ae_mem.mono fun _ hx => R.coord_bound hq i hx)
    S hS (fun _ _ => orderSign_skew _ _) (fun _ _ => orderSign_abs _ _) (by linarith) ?_
  filter_upwards [hp.ae_mem] with x hx
  let a := R.coord q i x
  have ha : |a| ≤ 1 := R.coord_bound hq i hx
  have h₁ : |a - a * R.mass q| ≤ ε := by
    rw [← mul_one_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr hw')]
    exact (mul_le_of_le_one_left (by linarith) ha).trans (by linarith)
  have hsm : Measurable (S x) := orderSign_meas measurable_const hF
  have hb : ∀ᵐ y ∂volume.restrict R.region, ‖S x y‖ ≤ 1 :=
    ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact orderSign_abs _ _
  have hpi : IntegrableOn p R.region := hp.cont.continuousOn.integrableOn_compact isCompact_Icc
  have hqi : IntegrableOn q R.region :=
    hq.smooth.continuous.continuousOn.integrableOn_compact isCompact_Icc
  refine (abs_sub_le a (a*R.mass q) _).trans ?_
  rw [two_mul]
  refine add_le_add h₁ ?_
  rw [hp.integral,← R.orderSign_avg hq i hx,← integral_sub
    (hqi.bdd_mul hsm.aestronglyMeasurable hb) (hpi.bdd_mul hsm.aestronglyMeasurable hb),
    ← Real.norm_eq_abs]
  have hm : (∫ y in R.region, q y - p y) ≤ ε := by
    rw [integral_sub hqi hpi]
    change R.mass q - R.mass p ≤ ε
    linarith [hp.mass]
  refine le_trans (norm_integral_le_of_norm_le (hqi.sub hpi) ?_) hm
  filter_upwards with y
  change ‖S x y * q y - S x y * p y‖ ≤ q y - p y
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hqp y))]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (hqp y)) (orderSign_abs _ _)

end Midpoint
