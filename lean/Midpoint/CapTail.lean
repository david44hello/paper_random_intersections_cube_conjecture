-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {Y : α → ℝ}

def capTail (μ : Measure α) (Y : α → ℝ) (t : ℝ) := μ.real {x | t < Y x}

theorem cap_chebyshev (hY : Measurable Y)
    (hi : Integrable (fun x => Y x^2) μ) (h₂ : (∫ x, Y x^2 ∂μ) = 1)
    {t : ℝ} (ht : 32 ≤ t) :
    capTail μ Y t ≤ 1/1024 ∧ 1/2 ≤ capTail μ Y (-t) := by
  have h₁ : 1024*μ.real {x | t < Y x} ≤ ∫ x, Y x^2 ∂μ :=
    subcost hi (fun _ => sq_nonneg _) (measurableSet_lt measurable_const hY)
      fun x hx => by change t < Y x at hx; nlinarith
  have h₀ : 1024*μ.real {x | -t < Y x}ᶜ ≤ ∫ x, Y x^2 ∂μ := by
    refine subcost hi (fun _ => sq_nonneg _) (measurableSet_lt measurable_const hY).compl ?_
    intro x hx
    change ¬(-t < Y x) at hx
    nlinarith
  rw [measureReal_compl (measurableSet_lt measurable_const hY),probReal_univ] at h₀
  unfold capTail
  constructor <;> linarith

theorem tail_abs (hY : Measurable Y)
    (hsym : ∀ t : ℝ, μ.real {x | Y x < -t} = μ.real {x | t < Y x})
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t < |Y x|} = 2 * capTail μ Y t := by
  have he : {x | t < |Y x|} = {x | t < Y x} ∪ {x | Y x < -t} := by
    ext x
    simp only [mem_ofPred_eq,mem_union,lt_abs]
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd : Disjoint {x | t < Y x} {x | Y x < -t} :=
    Set.disjoint_left.mpr fun x hx hy => by
      change t < Y x at hx
      change Y x < -t at hy
      linarith
  rw [he,measureReal_union hd (measurableSet_lt hY measurable_const),hsym,capTail,two_mul]

theorem cap_decay (hY : Measurable Y)
    (hi : Integrable (fun x => Y x^2) μ) (h₂ : (∫ x, Y x^2 ∂μ) = 1)
    (hmid : ∀ s t, capTail μ Y s * capTail μ Y t ≤ (capTail μ Y ((s+t)/2))^2)
    {t : ℝ} (ht : 32 ≤ t) : capTail μ Y (3*t) ≤ capTail μ Y t / 512 := by
  have h := hmid (-t) (3*t)
  rw [show (-t+3*t)/2 = t by ring] at h
  obtain ⟨h₁,h₀⟩ := cap_chebyshev hY hi h₂ ht
  have hp (u) : 0 ≤ capTail μ Y u := measureReal_nonneg
  linarith only [h,mul_le_mul_of_nonneg_right h₁ (hp t),mul_le_mul_of_nonneg_right h₀ (hp (3*t))]

theorem abs_fourth_iff {x t : ℝ} (ht : 0 ≤ t) :
    t^4 < x^4 ↔ t < |x| := by
  have h : |x| ^ 4 = x^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [← h]
  exact pow_lt_pow_iff_left₀ ht (abs_nonneg _) (by decide)

theorem fourth_decay (hY : Measurable Y)
    (hi : Integrable (fun x => Y x^2) μ) (h₂ : (∫ x, Y x^2 ∂μ) = 1)
    (hmid : ∀ s t, capTail μ Y s * capTail μ Y t ≤ (capTail μ Y ((s+t)/2))^2)
    (hsym : ∀ t : ℝ, μ.real {x | Y x < -t} = μ.real {x | t < Y x})
    {t : ℝ} (ht : 32^4 ≤ t) :
    μ.real {x | t < Y x ^ 4 / 81} ≤ μ.real {x | t < Y x ^ 4}/512 := by
  let u := Real.sqrt (Real.sqrt t)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have ht₀ : 0 ≤ t := by linarith
  have he : u^4 = t := by
    unfold u
    rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ht₀]
  have hu' : 32 ≤ u := by
    by_contra! hl
    exact (pow_lt_pow_left₀ hl hu (by decide : (4:ℕ) ≠ 0)).not_ge (he.trans_ge ht)
  have he₁ : {x | t < Y x ^ 4/81} = {x | 3*u < |Y x|} := by
    ext x
    simp only [mem_ofPred_eq, lt_div_iff₀ (by norm_num : (0:ℝ)<81),
      ← abs_fourth_iff (show 0 ≤ 3*u by positivity)]
    rw [mul_pow,he]; norm_num; ring_nf
  have he₂ : {x | t < Y x^4} = {x | u < |Y x|} := by
    ext x
    rw [mem_ofPred_eq,mem_ofPred_eq,← abs_fourth_iff hu,he]
  rw [he₁,he₂,tail_abs hY hsym (by positivity),tail_abs hY hsym hu]
  linarith only [cap_decay hY hi h₂ hmid hu']

theorem cap_fourth (μ : Measure α) [IsProbabilityMeasure μ]
    {Y : α → ℝ} (hY : Measurable Y) (hb : ∃ B, ∀ᵐ x ∂μ, |Y x| ≤ B)
    (h₂ : (∫ x, Y x ^ 2 ∂μ) = 1)
    (hmid : ∀ s t : ℝ, μ.real {x | s < Y x} * μ.real {x | t < Y x} ≤
      (μ.real {x | (s+t)/2 < Y x})^2)
    (hsym : ∀ t : ℝ, μ.real {x | Y x < -t} = μ.real {x | t < Y x}) :
    (∫ x, Y x ^ 4 ∂μ) ≤ 10000000000 := by
  obtain ⟨B,hb⟩ := hb
  have hi (m : ℕ) : Integrable (fun x => Y x ^ m) μ := by
    apply Integrable.of_bound (hY.pow_const _).aestronglyMeasurable (B^m)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx m
  by_contra! h
  have he := (hi 4).integral_eq_integral_meas_lt (ae_of_all _ fun _ => by
    change 0 ≤ Y _ ^ 4; positivity)
  have hf := ((hi 4).div_const 81).integral_eq_integral_meas_lt (ae_of_all _ fun _ => by
    change 0 ≤ Y _ ^ 4 / 81; positivity)
  rw [integral_div] at hf
  let T := fun t => μ.real {x | t < Y x ^ 4}
  let I := Ioc (0:ℝ) (32^4)
  let ν : Measure ℝ := volume.restrict (Ioi (0:ℝ))
  have ht : Integrable T ν := Integrable.of_integral_ne_zero (by
    change (∫ t in Ioi (0:ℝ), μ.real {x | t < Y x ^ 4}) ≠ 0
    rw [← he]; linarith)
  have hc : Integrable (I.indicator (1 : ℝ → ℝ)) ν :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((show IntegrableOn (fun _ : ℝ => (1:ℝ)) I volume from
        continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_measure
          Measure.restrict_le_self)
  have hI : (∫ t, I.indicator (1 : ℝ → ℝ) t ∂ν) = 32^4 := by
    rw [integral_indicator_one (show MeasurableSet I from measurableSet_Ioc)]
    unfold ν
    rw [Measure.real,
      Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr (show I ⊆ Ioi (0:ℝ) from
        fun _ hx => hx.1)]
    unfold I
    rw [Real.volume_Ioc]
    norm_num
  have hh : (∫ t, μ.real {x | t < Y x ^ 4 / 81} ∂ν) ≤ ∫ t, I.indicator (1 : ℝ → ℝ) t + T t / 512 ∂ν := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
      (hc.add (ht.div_const _)) ?_
    filter_upwards [show ∀ᵐ t ∂ν, 0 < t from ae_restrict_mem measurableSet_Ioi] with t h₀
    change μ.real {x | t < Y x ^ 4 / 81} ≤ I.indicator (1 : ℝ → ℝ) t + T t / 512
    by_cases h₁ : t ∈ I
    · rw [indicator_of_mem h₁]
      exact measureReal_le_one.trans (le_add_of_nonneg_right
        (div_nonneg measureReal_nonneg (by norm_num)))
    rw [indicator_of_notMem h₁,zero_add]
    exact fourth_decay hY (hi 2) h₂ hmid hsym (le_of_not_ge fun h' => h₁ ⟨h₀,h'⟩)
  rw [integral_add hc (ht.div_const _),hI,integral_div] at hh
  unfold ν T at hh
  linarith only [hh,he,hf,h]

end Midpoint
