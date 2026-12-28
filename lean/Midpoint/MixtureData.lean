-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LengthBudget

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {N : Set α}
    {q : ℝ → α → ℝ} {f : α → ℝ}

theorem UnitTest.mask (hf : UnitTest f) (hn : MeasurableSet N) :
    UnitTest (N.indicator f) :=
  ⟨hf.meas.indicator hn,indicator_nonneg (fun _ _ => hf.lo _),
    fun x => by by_cases h : x ∈ N <;> simp [h,hf.hi]⟩

theorem UnitTest.compl (hf : UnitTest f) : UnitTest (fun z => 1-f z) :=
  ⟨measurable_const.sub hf.meas,fun _ => sub_nonneg.mpr (hf.hi _),fun _ => sub_le_self _ (hf.lo _)⟩

theorem UnitTest.bound_mean (hf : UnitTest f) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ z, f z ∂μ) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg hf.lo, by simpa using integral_mono (hf.int (μ := μ)) (integrable_const _) hf.hi⟩

def mixMean (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) := ∫ z, q t z ∂μ
def mixThird (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) := ∫ z, q t z^3 ∂μ
def mixLog (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) := ∫ z, mulLog (q t z) ∂μ
def mixRatio (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) := mixThird μ q t / mixMean μ q t
def mixPivot (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) :=
  mixMean μ q t * Real.log (mixRatio μ q t) - 2 * mixLog μ q t
def mixInfo (μ : Measure α) (q : ℝ → α → ℝ) (u : α → ℝ) :=
  (∫ t, mixLog μ q t ∂triangular) - (∫ t, mulLog (mixMean μ q t) ∂triangular) +
    mulLog (∫ z, u z ∂μ) - ∫ z, mulLog (u z) ∂μ

def mixMask (N : Set α) (q : ℝ → α → ℝ) (t : ℝ) := N.indicator (q t)

theorem mixMask_unit (hq : UnitTest (Function.uncurry q)) (hn : MeasurableSet N) :
    UnitTest (Function.uncurry (mixMask N q)) := by
  have he : Function.uncurry (mixMask N q) = (Prod.snd ⁻¹' N).indicator (Function.uncurry q) := by
    ext p
    by_cases hh : p.2 ∈ N
    · have hp : p ∈ Prod.snd ⁻¹' N := hh
      simp [Function.uncurry,mixMask,hp,hh]
    have hp : p ∉ Prod.snd ⁻¹' N := hh
    simp [Function.uncurry,mixMask,hp,hh]
  rw [he]; exact hq.mask (measurable_snd hn)

theorem mix_row (hq : UnitTest (Function.uncurry q)) (t) : UnitTest (q t) :=
  hq.comp measurable_prodMk_left

theorem mix_col (hq : UnitTest (Function.uncurry q)) (z) : UnitTest (fun t => q t z) :=
  hq.comp measurable_prodMk_right

theorem mixMean_unit (hq : UnitTest (Function.uncurry q)) (μ : Measure α)
    [IsProbabilityMeasure μ] : UnitTest (mixMean μ q) := hq.avg

theorem mixLog_int (hq : UnitTest (Function.uncurry q)) (μ : Measure α)
    [IsProbabilityMeasure μ] : Integrable (mixLog μ q) triangular :=
  (hq.log_int (μ := triangular.prod μ)).integral_prod_left

theorem mix_total (hq : UnitTest (Function.uncurry q)) {u : α → ℝ}
    (hu : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z) :
    (∫ t, mixMean μ q t ∂triangular) = ∫ z, u z ∂μ :=
  (integral_integral_swap (hq.int (μ := triangular.prod μ))).trans (integral_congr_ae hu)

theorem mixInfo_nonneg (hq : UnitTest (Function.uncurry q)) {u : α → ℝ}
    (hu : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z) : 0 ≤ mixInfo μ q u := by
  have h : (∫ z, mulLog (∫ t, q t z ∂triangular) ∂μ) +
      (∫ t, mulLog (mixMean μ q t) ∂triangular) ≤
      (∫ t, mixLog μ q t ∂triangular) + mulLog (∫ t, mixMean μ q t ∂triangular) :=
    prod_gain hq triangular μ
  rw [mix_total hq hu,integral_congr_ae (hu.mono fun _ hz => congrArg mulLog hz)] at h
  unfold mixInfo
  linarith

omit [IsProbabilityMeasure μ] in
theorem mask_total (_hn : MeasurableSet N) {u : α → ℝ}
    (hu : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z) :
    ∀ᵐ z ∂μ, (∫ t, mixMask N q t z ∂triangular) = N.indicator u z := by
  filter_upwards [hu] with z hz
  by_cases h : z ∈ N <;> simp [mixMask,h,hz]

theorem mean_mask_sum (hf : UnitTest f) (hn : MeasurableSet N) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (∫ z, N.indicator f z ∂μ) + (∫ z, Nᶜ.indicator f z ∂μ) = ∫ z, f z ∂μ := by
  rw [← integral_add (hf.mask hn).int (hf.mask hn.compl).int]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ N <;> simp [h]

theorem mean_mask_le (hf : UnitTest f) (hn : MeasurableSet N) (μ : Measure α)
    [IsProbabilityMeasure μ] : (∫ z, N.indicator f z ∂μ) ≤ ∫ z, f z ∂μ := by
  rw [← mean_mask_sum hf hn]
  exact le_add_of_nonneg_right (integral_nonneg (hf.mask hn.compl).lo)

theorem log_mask_sum (hf : UnitTest f) (hn : MeasurableSet N) (μ : Measure α)
    [IsProbabilityMeasure μ] :
    (∫ z, mulLog (N.indicator f z) ∂μ) + (∫ z, mulLog (Nᶜ.indicator f z) ∂μ) =
    ∫ z, mulLog (f z) ∂μ := by
  rw [← integral_add (hf.mask hn).log_int (hf.mask hn.compl).log_int]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ N <;> simp [h,mulLog]

theorem mix_log_add (hq : UnitTest (Function.uncurry q)) (hn : MeasurableSet N)
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ t, mixLog μ (mixMask N q) t ∂triangular) +
    (∫ t, mixLog μ (mixMask Nᶜ q) t ∂triangular) = ∫ t, mixLog μ q t ∂triangular := by
  rw [← integral_add (mixLog_int (mixMask_unit hq hn) μ) (mixLog_int (mixMask_unit hq hn.compl) μ)]
  exact integral_congr_ae (ae_of_all _ fun t => log_mask_sum (mix_row hq t) hn μ)

theorem mulLog_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    mulLog y - mulLog x ≤ y-x := by
  have he := D_mono hx hxy hy
  unfold D at he
  unfold mulLog
  linarith

theorem mulLog_lower {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (1+Real.log x)*(y-x) ≤ mulLog y - mulLog x := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (x/y),mul_div_cancel₀ _ hy.ne'] at hh
  unfold mulLog
  linarith

/-- Retain the entropy of the discarded pairs by applying the two-factor
inequality to the complementary part of the density. -/
theorem mixInfo_lower (hq : UnitTest (Function.uncurry q)) {u : α → ℝ}
    (hu : UnitTest u) (hn : MeasurableSet N)
    (he : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z)
    {ε : ℝ} (h₀ : 0 < ∫ z, N.indicator u z ∂μ)
    (hl : -ε ≤ Real.log (∫ z, N.indicator u z ∂μ)) :
    (∫ t, mixLog μ (mixMask Nᶜ q) t ∂triangular) -
    (∫ z, mulLog (Nᶜ.indicator u z) ∂μ) - ε*(∫ z, Nᶜ.indicator u z ∂μ) ≤
      mixInfo μ q u := by
  have hm := mixMask_unit hq hn
  have hE := mask_total hn he
  have hgain := mixInfo_nonneg hm hE
  have h₁ := mixMean_unit hq μ
  have h₂ := mixMean_unit hm μ
  have hle : (∫ t, mulLog (mixMean μ q t) ∂triangular) -
      (∫ t, mulLog (mixMean μ (mixMask N q) t) ∂triangular) ≤
        (∫ z, u z ∂μ) - ∫ z, N.indicator u z ∂μ := by
    rw [← mix_total hq he,← mix_total hm hE,← integral_sub h₁.log_int h₂.log_int,
      ← integral_sub h₁.int h₂.int]
    exact integral_mono (h₁.log_int.sub h₂.log_int) (h₁.int.sub h₂.int)
      fun t => mulLog_upper (h₂.lo t) (mean_mask_le (mix_row hq t) hn μ) (h₁.hi t)
  have hx := mean_mask_le hu hn μ
  have hb := (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ)) hl)
    (sub_nonneg.mpr hx)).trans (mulLog_lower h₀ hx)
  rw [show (∫ z, Nᶜ.indicator u z ∂μ) =
    (∫ z, u z ∂μ) - ∫ z, N.indicator u z ∂μ from
    eq_sub_of_add_eq' (mean_mask_sum hu hn μ)]
  unfold mixInfo at *
  linarith only [hb,hle,hgain,log_mask_sum hu hn μ,mix_log_add hq hn μ]

end Midpoint
