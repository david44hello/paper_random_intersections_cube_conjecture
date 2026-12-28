-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Envelope
public import Midpoint.BoxCutoff
public import Midpoint.TriangleLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint
variable {n : ℕ} {R : Rect n} {p q : Density n} {F : Field n}

def columnError (p : Density n) (F : Field n) (i : Fin n) :=
  Real.sqrt 3 * (2 * (∫ x, |F.g i x| ∂law p) + (F.σ i).totalVariation.real univ)

theorem sqrt_twelve : Real.sqrt 12 = Real.sqrt 3 * 2 := by
  rw [show (12:ℝ) = 3 * 2^2 by norm_num,Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem test_on_coordinate (hF : Admissible p R.region F) (hq : SmoothPositive q)
    (i : Fin n) {φ : Density n}
    (hφ : ∀ x ∈ R.region, φ =ᶠ[𝓝 x] R.coord q i) :
    (∫ x, ∑ j, F.H x j i * fderiv ℝ φ x (Pi.single j 1)) =
      2 * ∫ x, F.H x i i * R.cond q i x := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hF.2.2.1] with x hx
  by_cases hr : x ∈ R.region
  · rw [(hφ x hr).fderiv_eq,Finset.sum_eq_single i]
    · change F.H x i i * along (R.coord q i) i x = _
      rw [R.coord_along hq]
      ring
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with h | h
      · rw [hx _ _ h,zero_mul]
      · change F.H x j i * along (R.coord q i) j x = _
        rw [R.coord_later hq h,mul_zero]
    · simp
  simp [hF.2.1 x hr]

theorem column_integral_bound (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F)
    (hqp : ∀ x, p x ≤ q x) {ε : ℝ} (he : 0 < ε) (hw : R.mass q ≤ 1+ε) (i : Fin n) :
    Real.sqrt 12 * (∫ x, F.H x i i * R.cond q i x) ≤
      columnCost p F i + ε * columnError p F i := by
  obtain ⟨φ,hφ,hc,hb,hl⟩ := box_cutoff (show IsCompact R.region from isCompact_Icc)
    (R.coord_smooth hq i) (fun _ hx => R.coord_bound hq i hx) he
  obtain ⟨hg,_,h⟩ := hF.2.2.2.2.2 i
  have ht := h φ hφ hc
  have ha : (fun x => φ x * F.g i x) =ᵐ[law p] fun x => R.coord q i x * F.g i x :=
    hp.ae_mem.mono fun x hx => congrArg (· * F.g i x) (hl x hx).eq_of_nhds
  rw [test_on_coordinate hF hq i hl,integral_congr_ae ha] at ht
  have h₁ := envelope_pairing hp hq hqp hw hg i
  have h₂ := (le_abs_self _).trans (abs_signedPair_le_totalVariation (F.σ i) hφ.continuous hb)
  rw [sqrt_twelve,mul_assoc,ht,columnCost,columnError,mul_left_comm ε,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith

def expense (R : Rect n) (p q : Density n) (F : Field n) (i : Fin n) (x : Space n) :=
  Real.sqrt 12 / columnCost p F i * ((F.H x i i * R.cond q i x) / p x)

theorem divide_density (hp : Carried R p) {f : Density n} (hi : Integrable f)
    (h₀ : ∀ᵐ x ∂volume, 0 ≤ f x) :
    Integrable (fun x => f x / p x) (law p) ∧
      (∫ x, f x / p x ∂law p) ≤ ∫ x, f x := by
  have hm := hp.cont.measurable.ennreal_ofReal
  have ht : ∀ᵐ x ∂volume, ENNReal.ofReal (p x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : (fun x => (ENNReal.ofReal (p x)).toReal • (f x / p x)) =
      {x | p x ≠ 0}.indicator f := by
    funext x
    rw [ENNReal.toReal_ofReal (hp.nonneg x),smul_eq_mul]
    by_cases h : p x = 0
    · simp [indicator,h]
    simp [indicator,h,mul_div_cancel₀]
  have hs : MeasurableSet {x | p x ≠ 0} := hp.cont.measurable (measurableSet_singleton (0:ℝ)).compl
  rw [law,integrable_withDensity_iff_integrable_smul' hm ht,
    integral_withDensity_eq_integral_toReal_smul hm ht,he,integral_indicator hs]
  exact ⟨hi.indicator hs,setIntegral_le_integral hi h₀⟩

theorem expense_bound (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (hqp : ∀ x, p x ≤ q x) {ε : ℝ}
    (he : 0 < ε) (hw : R.mass q ≤ 1+ε) (i : Fin n) :
    Integrable (expense R p q F i) (law p) ∧
    (∫ x, expense R p q F i x ∂law p) ≤ 1 + ε * (columnError p F i / columnCost p F i) := by
  have hc := (R.cond_smooth hq i).continuous
  have hc' := columnCost_pos hp.cont hp.compact hp.nonneg hp.total hp.inside hF i
  obtain ⟨C,hC⟩ := (show IsCompact R.region from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  have hi : Integrable (fun x => F.H x i i * R.cond q i x) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := R.region) ?_).mp ?_
    · intro x hx
      by_contra h
      exact hx (by simp [hF.2.1 x h])
    · have hj : Integrable (fun x => R.cond q i x * F.H x i i) (volume.restrict R.region) :=
        (hF.1 i i).restrict.bdd_mul hc.aestronglyMeasurable
          ((ae_restrict_mem (show MeasurableSet R.region from measurableSet_Icc)).mono fun x hx => hC x hx)
      simpa only [mul_comm,IntegrableOn] using hj
  obtain ⟨hj,hb⟩ := divide_density hp hi
    (hF.2.2.2.1.mono fun x hx => mul_nonneg (hx i) (R.cond_pos hq i x).le)
  refine ⟨hj.const_mul _,?_⟩
  unfold expense
  rw [integral_const_mul,div_mul_eq_mul_div,div_le_iff₀ hc']
  exact (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans
    ((column_integral_bound hp hq hF hqp he hw i).trans_eq (by field_simp))

theorem cond_telescope (hq : SmoothPositive q) (R : Rect n) (x : Space n) :
    (∑ i, Real.log (R.cond q i x)) = Real.log (q x) - Real.log (R.mass q) := by
  let f := fun k => Real.log (R.marginal q k x)
  have he (i : Fin n) : Real.log (R.cond q i x) =
      (f (i.val+1) - f i.val) - Real.log (R.side i) := by
    rw [Rect.cond,Real.log_div (R.mpos hq _ _).ne'
      (mul_pos (R.side_pos i) (R.mpos hq _ _)).ne',
      Real.log_mul (R.side_pos i).ne' (R.mpos hq _ _).ne']
    unfold f
    ring
  have ht : (∑ i : Fin n, (f (i.val+1) - f i.val)) = f n - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,ht,← Real.log_prod (fun i _ => (R.side_pos i).ne')]
  unfold f
  rw [Rect.marginal_full,Rect.marginal_zero,Rect.mass,R.integral,
    Real.log_mul R.size_pos.ne' (by rw [← R.marginal_zero q x]; exact (R.mpos hq _ _).ne')]
  unfold Rect.size
  ring

end Midpoint
