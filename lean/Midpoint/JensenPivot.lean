-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.EntropyGain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem log_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    2 * mulLog x ≤ x * (Real.log y - 1) + x^3 / y := by
  rcases hx.eq_or_lt with h|h
  · simp [mulLog,← h]
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos h 2) hy)
  rw [Real.log_div (by positivity) hy.ne',Real.log_pow] at hl
  push_cast at hl
  have hh := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub,mul_sub,← mul_div_assoc,show x*x^2 = x^3 by ring] at hh
  unfold mulLog
  linarith

theorem UnitTest.log_int {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : UnitTest f) :
    Integrable (fun x => mulLog (f x)) μ := by simpa using xlog_int (μ := μ) hf 0

theorem line_jensen (hK : MeasurableSet K) (i : Fin n) :
    2 * (∫ x, mulLog (retention K i x) ∂Face.μ n) ≤
      (Face.μ n).real K * pivotLog K i := by
  have ht := line_unit hK i
  rcases (show 0 ≤ (Face.μ n).real K from measureReal_nonneg).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    have he : retention K i =ᵐ[Face.μ n] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ ht.lo) ht.int).mp
        ((line_total hK i).trans hz.symm)
    have h : (fun x => mulLog (retention K i x)) =ᵐ[Face.μ n] fun _ => (0:ℝ) := by
      filter_upwards [he] with x hx; simp [hx,mulLog]
    rw [integral_congr_ae h,integral_zero,mul_zero]
  let y := lineCube K i / (Face.μ n).real K
  have hy : 0 < y := div_pos ((pow_pos hp _).trans_le (lineCube_bounds hK i).1) hp
  have h : 2 * (∫ x, mulLog (retention K i x) ∂Face.μ n) ≤
      ∫ x, retention K i x * (Real.log y-1) + retention K i x ^ 3 / y ∂Face.μ n := by
    rw [← integral_const_mul]
    exact integral_mono (ht.log_int.const_mul _)
      ((ht.int.mul_const _).add ((ht.natpow 3).int.div_const _))
      (fun x => log_tangent (ht.lo x) hy)
  rw [integral_add (ht.int.mul_const _) ((ht.natpow 3).int.div_const _),integral_mul_const,
    integral_div,line_total hK] at h
  have he : lineCube K i / y = (Face.μ n).real K := (div_eq_iff hy.ne').mpr (by
    unfold y; field_simp)
  refine h.trans_eq ?_
  change (Face.μ n).real K * (Real.log y-1) + lineCube K i/y = (Face.μ n).real K * Real.log y
  rw [he]
  ring

def lineRate (K : Set (Space n)) (i : Fin n) (s z : Space n) :=
  retention (insideFiber K s) i z

def rateLog (K : Set (Space n)) (i : Fin n) (s : Space n) :=
  ∫ z, mulLog (lineRate K i s z) ∂Face.μ n

def pairLengths (K : Set (Space n)) (i : Fin n) (s z : Space n) :=
  B K i (s+offset s z) * B K i (s-offset s z)

def productLog (K : Set (Space n)) (i : Fin n) (s : Space n) :=
  ∫ z, mulLog (pairLengths K i s z) ∂Face.μ n

theorem lineRate_mean (hK : Body K) (i : Fin n) (s : Space n) :
    (∫ z, lineRate K i s z ∂Face.μ n) = R₂ K s :=
  (line_total (insideFiber_meas hK s) i).trans (insideFiber_mass K s)

theorem lineRate_section (hK : Inside K) (i : Fin n) (s : Space n)
    {z : Space n} (hz : z ∈ cube n) {t : ℝ} (ht : |t| < 1) :
    lineRate K i (Function.update s i t) z =
      pairProb (B K i (s+offset s z)) (B K i (s-offset s z)) t := by
  rw [← tests_on_lines hK hK i _ _ ht,lineRate,retention,Measure.real,Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [marginal_ae] with v hv
  have he : Function.update z i v ∈ cube n := by
    apply cube_mem.mpr
    intro j
    by_cases e : j=i
    · simpa [e] using (abs_le.mpr hv)
    simpa [e] using cube_mem.mp hz j
  simp [lineSet,insideFiber,he,fiber,cubePair_update]

theorem lineRate_average (hK : Inside K) (i : Fin n) (s : Space n)
    {z : Space n} (hz : z ∈ cube n) :
    (∫ t, lineRate K i (Function.update s i t) z ∂triangular) =
      pairLengths K i s z := by
  refine (integral_congr_ae (triangular_ae.mono fun t ht => lineRate_section hK i s hz ht)).trans ?_
  exact pair_mean (hK.range i _) (hK.range i _)

theorem lineRate_test (hK : Body K) (i : Fin n) :
    UnitTest (Function.uncurry (lineRate K i)) :=
  ⟨fiber_line_meas hK i,fun _ => measureReal_nonneg, fun _ => measureReal_le_one⟩

theorem pairLengths_test (hK : Inside K) (i : Fin n) :
    UnitTest (Function.uncurry (pairLengths K i)) :=
  ((B_unit hK i).comp cubePair_cont.measurable.fst).mul
    ((B_unit hK i).comp cubePair_cont.measurable.snd)

theorem log_section {F : Space n → Space n → ℝ} (h : UnitTest (Function.uncurry F)) :
    Measurable (fun s => ∫ z, mulLog (F s z) ∂Face.μ n) ∧
    Integrable (fun s => ∫ z, mulLog (F s z) ∂Face.μ n) (centers n) :=
  ⟨(mulLog_cont.measurable.comp h.meas).stronglyMeasurable.integral_prod_right'.measurable,
    (h.log_int (μ := (centers n).prod (Face.μ n))).integral_prod_left⟩

theorem info_point (hK : Inside K) (i : Fin n) (s : Space n) :
    productLog K i s + (∫ t, mulLog (R₂ K (Function.update s i t)) ∂triangular) ≤
      (∫ t, rateLog K i (Function.update s i t) ∂triangular) +
        mulLog (lineMean (R₂ K) i s) := by
  have h : UnitTest (fun p : ℝ × Space n => lineRate K i (Function.update s i p.1) p.2) :=
    (lineRate_test hK.body i).comp
      (p := fun p : ℝ × Space n => (Function.update s i p.1,p.2)) (by fun_prop)
  have hg := prod_gain h triangular (Face.μ n)
  have he : (∫ z, mulLog (∫ t, lineRate K i (Function.update s i t) z ∂triangular) ∂Face.μ n) =
      productLog K i s := by
    apply integral_congr_ae
    filter_upwards [Face.ae_cube n] with z hz
    rw [lineRate_average hK i s hz]
  simp_rw [lineRate_mean hK.body i, he] at hg
  exact hg

def varianceGain (K : Set (Space n)) (i : Fin n) :=
  (∫ s, fiberPivot K i s ∂centers n) - 2 * ∫ s, rateLog K i s ∂centers n

def infoGain (K : Set (Space n)) (i : Fin n) :=
  (∫ s, rateLog K i s ∂centers n) - logMoment (R₂ K) 0 +
    logMoment (lineMean (R₂ K) i) 0 - ∫ s, productLog K i s ∂centers n

theorem varianceGain_nonneg (hK : Body K) (i : Fin n) : 0 ≤ varianceGain K i := by
  rw [varianceGain,sub_nonneg,← integral_const_mul]
  refine integral_mono ((log_section (lineRate_test hK i)).2.const_mul _)
    (fiberPivot_int hK i) ?_
  intro s
  have h := line_jensen (insideFiber_meas hK s) i
  rw [insideFiber_mass] at h
  exact h

theorem infoGain_nonneg (hK : Inside K) (i : Fin n) : 0 ≤ infoGain K i := by
  let R := fun s => mulLog (R₂ K s)
  let P := fun s => mulLog (lineMean (R₂ K) i s)
  have hr : Integrable R (centers n) := (R₂_unit hK.body).log_int
  have hp : Integrable P (centers n) := (lineMean_unit (R₂_unit hK.body) i).log_int
  have hm : Measurable R := mulLog_cont.measurable.comp (R₂_unit hK.body).meas
  obtain ⟨htm,hti⟩ := log_section (lineRate_test hK.body i)
  have ht : Integrable (rateLog K i) (centers n) := hti
  have hv : Integrable (productLog K i) (centers n) := (log_section (pairLengths_test hK i)).2
  have hi {g : Density n} (hg : Measurable g) (h : Integrable g (centers n)) :
      Integrable (fun s => ∫ t, g (Function.update s i t) ∂triangular) (centers n) :=
    (((refresh_preserving (μ := triangular) i).integrable_comp hg.aestronglyMeasurable).mpr h).integral_prod_left
  have hh : (∫ s, productLog K i s + (∫ t, R (Function.update s i t) ∂triangular) ∂centers n) ≤
      ∫ s, (∫ t, rateLog K i (Function.update s i t) ∂triangular) + P s ∂centers n :=
    integral_mono (hv.add (hi hm hr)) ((hi htm ht).add hp) (info_point hK i)
  rw [integral_add hv (hi hm hr),integral_add (hi (g := rateLog K i) htm ht) hp,
    centers,refresh_integral i hm hr,refresh_integral (f := rateLog K i) i htm ht] at hh
  simp only [infoGain,logMoment,add_zero,centers]
  unfold R P at hh
  linarith only [hh]

theorem mulLog_product (a b : ℝ) :
    mulLog (a*b) = mulLog a * b + a * mulLog b := by
  by_cases ha : a=0
  · simp [mulLog,ha]
  by_cases hb : b=0
  · simp [mulLog,hb]
  unfold mulLog
  rw [Real.log_mul ha hb]
  ring

theorem productLog_total (hK : Inside K) (i : Fin n) :
    (∫ s, productLog K i s ∂centers n) =
    2*(1-loss K)*(∫ x, mulLog (B K i x) ∂Face.μ n) := by
  let g := fun q : Space n × Space n => mulLog (B K i q.1 * B K i q.2)
  have hb := B_unit hK i
  have hm : Measurable g := mulLog_cont.measurable.comp
    ((hb.meas.comp measurable_fst).mul (hb.meas.comp measurable_snd))
  have hi : Integrable (fun p => g (cubePair p)) ((centers n).prod (Face.μ n)) :=
    (pairLengths_test hK i).log_int
  have he : (∫ s, productLog K i s ∂centers n) = ∫ q, g q ∂(Face.μ n).prod (Face.μ n) :=
    (integral_prod _ hi).symm.trans (transfer (cubePair_preserving n) hm)
  have ht : Integrable (fun x => mulLog (B K i x)) (Face.μ n) := hb.log_int
  have hj : Integrable (B K i) (Face.μ n) := hb.int
  rw [he]
  unfold g
  simp_rw [mulLog_product]
  rw [integral_add (ht.mul_prod hj) (hj.mul_prod ht),
    integral_prod_mul (f := fun x => mulLog (B K i x)) (g := B K i),
    integral_prod_mul (f := B K i) (g := fun x => mulLog (B K i x)),B_mean hK]
  ring

end Midpoint
