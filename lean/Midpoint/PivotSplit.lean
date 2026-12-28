-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MixtureData

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {N : Set α}
  {f : α → ℝ} {q : ℝ → α → ℝ} {t ε : ℝ}

theorem third_bounds (hf : UnitTest f) (μ : Measure α) [IsProbabilityMeasure μ] :
    (∫ z, f z ∂μ)^3 ≤ (∫ z, f z^3 ∂μ) ∧ (∫ z, f z^3 ∂μ) ≤ ∫ z, f z ∂μ := by
  let m := ∫ z, f z ∂μ
  have hm := (hf.bound_mean μ).1
  constructor
  · have h : (∫ z, (3*m^2)*f z - 2*m^3 ∂μ) ≤ ∫ z, f z^3 ∂μ := by
      refine integral_mono ((hf.int.const_mul _).sub (integrable_const _)) (hf.natpow 3).int ?_
      intro z
      change 3*m^2*f z-2*m^3 ≤ f z^3
      have hp : 0 ≤ f z+2*m := add_nonneg (hf.lo z) (mul_nonneg (by norm_num) hm)
      nlinarith only [mul_nonneg (sq_nonneg (f z-m)) hp]
    rw [integral_sub (hf.int.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at h
    unfold m at h
    linarith only [h]
  exact integral_mono (hf.natpow 3).int hf.int fun z =>
    pow_le_of_le_one (hf.lo _) (hf.hi _) (by decide : (3:ℕ) ≠ 0)

def mixScale (μ : Measure α) (q : ℝ → α → ℝ) (t : ℝ) :=
  if mixMean μ q t = 0 then 1 else mixRatio μ q t

theorem mixScale_formula (hq : UnitTest (Function.uncurry q)) (μ : Measure α)
    [IsProbabilityMeasure μ] (t : ℝ) :
    let y := mixScale μ q t
    0 < y ∧ y ≤ 1 ∧ mixMean μ q t ^ 2 ≤ y ∧
    mixThird μ q t / y = mixMean μ q t ∧ Real.log y = Real.log (mixRatio μ q t) := by
  have hl : mixMean μ q t ^ 3 ≤ mixThird μ q t ∧ mixThird μ q t ≤ mixMean μ q t :=
    third_bounds (mix_row hq t) μ
  dsimp [mixScale]
  rcases (mixMean_unit hq μ).lo t |>.eq_or_lt with hz|hp
  · have hv := hl.1
    rw [← hz] at hv
    have he : mixThird μ q t = 0 := by linarith [hl.2]
    simp [mixRatio,he,← hz]
  have hu : 0 < mixThird μ q t := (pow_pos hp 3).trans_le hl.1
  rw [ite_eq_right hp.ne',mixRatio]
  exact ⟨div_pos hu hp,(div_le_one hp).mpr hl.2,(le_div_iff₀ hp).mpr
    (by rw [← pow_succ]; exact hl.1),by field_simp,rfl⟩

def splitGain (μ : Measure α) (N : Set α) (q : ℝ → α → ℝ) (ε t : ℝ) :=
  mixPivot μ q t - (mixThird μ (mixMask Nᶜ q) t - (1+ε)*mixMean μ (mixMask Nᶜ q) t -
    2*mixLog μ (mixMask Nᶜ q) t)

def nearSquare (N : Set α) (f : α → ℝ) (a : ℝ) :=
  N.indicator (fun z => f z * (f z-a)^2)

theorem nearSquare_unit (hf : UnitTest f) (hn : MeasurableSet N)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : UnitTest (nearSquare N f a) := by
  have h : UnitTest (fun z => (f z-a)^2) :=
    ⟨(hf.meas.sub_const _).pow_const _,fun _ => sq_nonneg _,fun z =>
      (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
        ⟨by linarith [ha.2,hf.lo z],by linarith [ha.1,hf.hi z]⟩)⟩
  exact (hf.mul h).mask hn

theorem split_tangent (hf : UnitTest f) (N : Set α) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (z : α) :
    2 * mulLog (f z) + nearSquare N f (Real.sqrt y) z +
        ((Nᶜ.indicator f z)^3 + (Real.log y-1)*(Nᶜ.indicator f z) - 2*mulLog (Nᶜ.indicator f z)) ≤
      (Real.log y-1)*f z + (f z)^3/y := by
  by_cases hz : z ∈ N
  · rw [nearSquare,indicator_of_mem hz,indicator_of_notMem (show z ∉ Nᶜ from not_not.mpr hz)]
    simp only [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,
      show mulLog 0 = 0 from zero_mul _,sub_zero,add_zero]
    rw [mul_comm (Real.log y-1)]
    exact log_tangent_gap (hf.lo z) hy hu
  rw [nearSquare,indicator_of_notMem hz,indicator_of_mem (show z ∈ Nᶜ from hz)]
  linarith only [le_div_self (pow_nonneg (hf.lo z) 3) hy hu]

theorem splitGain_lower (hq : UnitTest (Function.uncurry q)) (hn : MeasurableSet N)
    (hl : -ε ≤ Real.log (mixScale μ q t) ∨ mixMean μ (mixMask Nᶜ q) t = 0) :
    (∫ z, nearSquare N (q t) (Real.sqrt (mixScale μ q t)) z ∂μ) ≤ splitGain μ N q ε t := by
  let y := mixScale μ q t
  obtain ⟨hy,hu,_,he,hlog⟩ := mixScale_formula hq μ t
  have hf := mix_row hq t
  have hg := hf.mask hn.compl
  have hs := nearSquare_unit hf hn ⟨Real.sqrt_nonneg y,Real.sqrt_le_one.mpr hu⟩
  have ha : Integrable (fun z => 2*mulLog (q t z) + nearSquare N (q t) (Real.sqrt y) z) μ :=
    (hf.log_int.const_mul _).add hs.int
  let g := Nᶜ.indicator (q t)
  have hb : Integrable (fun z => (g z)^3 + (Real.log y-1)*g z) μ :=
    (hg.natpow 3).int.add (hg.int.const_mul _)
  have hc : Integrable (fun z => (g z)^3 + (Real.log y-1)*g z - 2*mulLog (g z)) μ :=
    hb.sub (hg.log_int.const_mul _)
  have h : (∫ z, 2*mulLog (q t z) + nearSquare N (q t) (Real.sqrt y) z +
        ((g z)^3 + (Real.log y-1)*g z - 2*mulLog (g z)) ∂μ) ≤
      ∫ z, (Real.log y-1)*q t z + (q t z)^3/y ∂μ :=
    integral_mono (ha.add hc) ((hf.int.const_mul _).add ((hf.natpow 3).int.div_const _))
      (split_tangent hf N hy hu)
  rw [integral_add ha hc,integral_add (hf.log_int.const_mul _) hs.int,integral_sub hb
      (hg.log_int.const_mul _),integral_add (hg.natpow 3).int (hg.int.const_mul _),
    integral_add (hf.int.const_mul _) ((hf.natpow 3).int.div_const _),integral_div] at h
  simp_rw [integral_const_mul] at h
  have hl' : 0 ≤ (Real.log y + ε) * mixMean μ (mixMask Nᶜ q) t := by
    rcases hl with h₁|h₁
    · exact mul_nonneg (by unfold y; linarith) (integral_nonneg hg.lo)
    rw [h₁,mul_zero]
  unfold splitGain mixPivot
  rw [← hlog]
  unfold y at h
  unfold y at hl'
  unfold mixThird mixMean at he
  simp only [mixLog, mixMean, mixThird, mixMask] at hl' ⊢
  linarith only [h, he, hl']

theorem mixThird_unit (hq : UnitTest (Function.uncurry q)) (μ : Measure α)
    [IsProbabilityMeasure μ] : UnitTest (mixThird μ q) := (hq.natpow 3).avg

def farYield (u : α → ℝ) (q : ℝ → α → ℝ) (ε : ℝ) (z : α) :=
    (∫ t, (q t z)^3 ∂triangular) - (1+3*ε)*u z - 2*mulLog (u z)

theorem farYield_int (hq : UnitTest (Function.uncurry q)) {u : α → ℝ} (hu : UnitTest u)
    (μ : Measure α) [IsProbabilityMeasure μ] (ε : ℝ) : Integrable (farYield u q ε) μ :=
  (((((hq.natpow 3).int (μ := triangular.prod μ)).integral_prod_right).sub
    (hu.int.const_mul _))).sub (hu.log_int.const_mul _)

theorem farYield_eq (hq : UnitTest (Function.uncurry q)) {u : α → ℝ} (hu : UnitTest u)
    (μ : Measure α) [IsProbabilityMeasure μ] (ε : ℝ) :
    (∫ z, farYield u q ε z ∂μ) = (∫ t, mixThird μ q t ∂triangular) -
      (1+3*ε)*(∫ z, u z ∂μ) - 2*(∫ z, mulLog (u z) ∂μ) := by
  have hi : Integrable (fun z => ∫ t, (q t z)^3 ∂triangular) μ :=
    ((hq.natpow 3).int (μ := triangular.prod μ)).integral_prod_right
  unfold farYield
  rw [integral_sub (f := fun z => (∫ t, (q t z)^3 ∂triangular) - (1+3*ε)*u z)
    (hi.sub (hu.int.const_mul _)) (hu.log_int.const_mul _),
    integral_sub hi (hu.int.const_mul _),integral_const_mul,integral_const_mul]
  have hi' : Integrable (Function.uncurry (fun t z => (q t z)^3)) (triangular.prod μ) :=
    (hq.natpow 3).int
  rw [← integral_integral_swap hi']
  rfl

theorem splitGain_int (hq : UnitTest (Function.uncurry q)) (hn : MeasurableSet N)
    (hi : Integrable (mixPivot μ q) triangular) (ε : ℝ) :
    Integrable (splitGain μ N q ε) triangular := by
  have hg := mixMask_unit hq hn.compl
  exact hi.sub (((mixThird_unit hg μ).int.sub ((mixMean_unit hg μ).int.const_mul _)).sub
    ((mixLog_int hg μ).const_mul _))

theorem gain_budget (hq : UnitTest (Function.uncurry q)) {u : α → ℝ}
    (hu : UnitTest u) (hn : MeasurableSet N)
    (he : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z)
    (h₀ : 0 < ∫ z, N.indicator u z ∂μ) (hl : -ε ≤ Real.log (∫ z, N.indicator u z ∂μ))
    (hi : Integrable (mixPivot μ q) triangular) :
    (∫ t, splitGain μ N q ε t ∂triangular) +
      (∫ z, farYield (Nᶜ.indicator u) (mixMask Nᶜ q) ε z ∂μ) ≤
      (∫ t, mixPivot μ q t ∂triangular) + 2*mixInfo μ q u := by
  have hg := mixMask_unit hq hn.compl
  have h₁ := (mixThird_unit hg μ).int (μ := triangular)
  have h₂ := (mixMean_unit hg μ).int (μ := triangular)
  have h₃ := mixLog_int hg μ
  let g := mixMask Nᶜ q
  have ht : Integrable (fun t => mixThird μ g t - (1+ε)*mixMean μ g t) triangular :=
    h₁.sub (h₂.const_mul _)
  have hv : Integrable (fun t => mixThird μ g t - (1+ε)*mixMean μ g t -
      2*mixLog μ g t) triangular := ht.sub (h₃.const_mul _)
  unfold splitGain
  rw [integral_sub hi hv,integral_sub ht (h₃.const_mul _),
    integral_sub h₁ (h₂.const_mul _),integral_const_mul,integral_const_mul,
    farYield_eq hg (hu.mask hn.compl) μ ε,mix_total hg (mask_total hn.compl he)]
  linarith only [mixInfo_lower hq hu hn he h₀ hl]

theorem gain_from_band (hq : UnitTest (Function.uncurry q)) (hn : MeasurableSet N)
    {u : α → ℝ} (hu : UnitTest u) (he : ∀ᵐ z ∂μ, (∫ t, q t z ∂triangular) = u z)
    (h₀ : 0 < ∫ z, N.indicator u z ∂μ) (hl : -ε ≤ Real.log (∫ z, N.indicator u z ∂μ))
    (hi : Integrable (mixPivot μ q) triangular)
    (hr : ∀ t, |t| < 1 →
      -ε ≤ Real.log (mixScale μ q t) ∨ mixMean μ (mixMask Nᶜ q) t = 0)
    {δ v : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : ∀ t ∈ Icc (1/2) (1-2*δ), ∀ a : ℝ,
      v/(8*(1-t)^2) ≤ ∫ z, nearSquare N (q t) a z ∂μ) :
    v/8*Real.log (1/(4*δ)) + (∫ z, farYield (Nᶜ.indicator u) (mixMask Nᶜ q) ε z ∂μ) ≤
      (∫ t, mixPivot μ q t ∂triangular) + 2*mixInfo μ q u := by
  refine le_trans (add_le_add ?_ le_rfl) (gain_budget hq hu hn he h₀ hl hi)
  have hpos : ∀ᵐ t ∂triangular, 0 ≤ splitGain μ N q ε t := by
    filter_upwards [triangular_ae] with t ht
    refine le_trans ?_ (splitGain_lower hq hn (hr t ht))
    exact integral_nonneg (indicator_nonneg (fun z _ => mul_nonneg ((mix_row hq t).lo z)
      (sq_nonneg _)))
  rcases le_total v 0 with hv|hv
  · have hlog : 0 ≤ Real.log (1/(4*δ)) :=
      Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog).trans (integral_nonneg_of_ae hpos)
  have hj := splitGain_int hq hn hi ε
  rw [← log_band hd hd']
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (1/2) (1-2*δ)) hj hpos)
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => div_nonneg hv (by positivity))
    hj.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht' : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact (hb t ht _).trans (splitGain_lower hq hn (hr t ht'))

end Midpoint
