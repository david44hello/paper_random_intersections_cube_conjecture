-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FreeExtension

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K T : Set (Space n)} {i : Fin n}

theorem marginal_odd : (∫ t, t ∂Face.marginal) = 0 := by
  have h := (origin_line (b := 1) ⟨zero_le_one,le_rfl⟩).1
  rw [Measure.restrict_eq_self_of_ae_mem marginal_ae] at h
  exact h

theorem marginal_corr {A : Set ℝ} (hA : MeasurableSet A) :
    |∫ t in A, t ∂Face.marginal| ≤ 2*Face.marginal.real A*(1-Face.marginal.real A) := by
  have h₁ : ∀ᵐ t ∂Face.marginal, ‖t‖ ≤ (1:ℝ) := marginal_ae.mono fun t ht => by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ht
  have hi : Integrable (fun t : ℝ => t) Face.marginal :=
    Integrable.of_bound measurable_id.aestronglyMeasurable 1 h₁
  have hb (S : Set ℝ) : |∫ t in S, t ∂Face.marginal| ≤ Face.marginal.real S := by
    simpa [Measure.real] using norm_integral_le_of_norm_le_const
      (f := fun t : ℝ => t) (μ := Face.marginal.restrict S) (C := 1) (ae_restrict_of_ae h₁)
  have h₂ := hb Aᶜ
  rw [measureReal_compl hA,probReal_univ,
    show Aᶜ = univ \ A by ext; simp, setIntegral_sdiff hA hi.integrableOn (subset_univ _),
    setIntegral_univ,marginal_odd,zero_sub,abs_neg] at h₂
  have hp : 0 ≤ Face.marginal.real A := measureReal_nonneg
  have hu : Face.marginal.real A ≤ 1 := measureReal_le_one
  linarith only [mul_le_mul_of_nonneg_right (hb A) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_right h₂ hp]

theorem corr_raw (hK : Body K) (i : Fin n) {Y : Density n} (hy : Continuous Y)
    (he : ∀ x t, Y (Function.update x i t) = Y x) :
    |∫ x in K, x i * Y x ∂Face.μ n| ≤
      2 * ∫ x in K, |Y x| * (1-retention K i x) ∂Face.μ n := by
  let f := fun x : Space n => x i * Y x
  let g := fun x => |Y x| * (1-retention K i x)
  have hm := hK.compact.measurableSet
  have hf : Continuous f := (continuous_apply i).mul hy
  have ht := line_unit hm i
  have hi := (Face.int hf).indicator hm
  have hs : Measurable g := hy.abs.measurable.mul ht.compl.meas
  have hb : Integrable g (Face.μ n) := by
    apply (Face.int hy.abs).mono' hs.aestronglyMeasurable
    filter_upwards with x
    simp only [g,Real.norm_eq_abs,abs_mul,abs_abs,abs_of_nonneg (ht.compl.lo x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (ht.compl.hi x)
  have hk : Integrable (fun x => retention K i x * g x) (Face.μ n) := by
    apply hb.mono' (ht.meas.mul hs).aestronglyMeasurable
    filter_upwards with x
    have hg : 0 ≤ g x := mul_nonneg (abs_nonneg _) (ht.compl.lo x)
    change ‖retention K i x * g x‖ ≤ g x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hg]
    exact mul_le_of_le_one_left hg (ht.abs _)
  change |∫ x in K, f x ∂Face.μ n| ≤ 2 * ∫ x in K, g x ∂Face.μ n
  have h₀ : ∀ x t, g (Function.update x i t) = g x := by
    intro x t
    simp only [g,he,retention_update]
  rw [average_line hm i hs hb h₀,← integral_indicator hm,← integral_const_mul,Face.μ,
    ← refresh_integral i (hf.measurable.indicator hm) hi,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hk.const_mul 2) ?_
  filter_upwards with x
  have ha : MeasurableSet (lineSet K i x) := hm.preimage (measurable_update x)
  have h : (fun t => K.indicator f (Function.update x i t)) =
      (lineSet K i x).indicator (fun t => t*Y x) := by
    ext t
    by_cases hh : Function.update x i t ∈ K <;> simp [indicator,lineSet,f,he,hh]
  rw [Real.norm_eq_abs,h,integral_indicator ha,integral_mul_const,abs_mul]
  unfold g retention
  exact (mul_le_mul_of_nonneg_right (marginal_corr ha) (abs_nonneg _)).trans_eq (by ring)

theorem FreeExtension.corr_unit (h : FreeExtension K T i) (Y : Space n →ₗ[ℝ] ℝ)
    (he : ∀ x t, Y (Function.update x i t) = Y x)
    (hv : (∫ x, Y x^2 ∂uniform K) = 1) :
    |∫ x, x i*Y x ∂uniform K| ≤ 2000 * (1-ratioMass K T)^(3/4:ℝ) := by
  have := uniform_prob h.body
  have hc := Y.continuous_of_finiteDimensional
  have hq := h.sub.trans h.cube
  have ht := (line_unit h.body.compact.measurableSet i).compl
  let f := fun x => 1-retention K i x
  have h₀ : 0 ≤ 1-ratioMass K T := sub_nonneg.mpr h.range.2
  have hp : Real.HolderConjugate 4 (4/3) := ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨B,hB⟩ := h.body.compact.exists_bound_of_continuousOn hc.continuousOn
  have hi : MemLp (fun x => |Y x|) (ENNReal.ofReal 4) (uniform K) := by
    refine MemLp.of_bound hc.abs.aestronglyMeasurable B ?_
    filter_upwards [uniform_interior h.body] with x hx
    simpa using hB x (interior_subset hx)
  have hj : MemLp f (ENNReal.ofReal (4/3)) (uniform K) :=
    MemLp.of_bound ht.meas.aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using ht.abs x)
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ ht.lo) hi hj
  have h₁ : (∫ x, |Y x| ^ (4:ℝ) ∂uniform K) ≤ (1000:ℝ)^4 := by
    simp_rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show ∀ a : ℝ, |a|^4 = a^4 by intro a; rw [show 4=2*2 by decide,pow_mul,pow_mul,sq_abs]]
    exact (linear_fourth_unit h.body hq Y hv).trans (by norm_num)
  have h₂ : (∫ x, f x^(4/3:ℝ) ∂uniform K) ≤ 1-ratioMass K T := by
    refine le_trans ?_ h.mean_loss
    exact integral_mono (ht.rpow (by norm_num : (0:ℝ) ≤ 4/3)).int ht.int
      fun x => Real.rpow_le_self_of_le_one (ht.lo _) (ht.hi _) (by norm_num)
  have h₃ : (∫ x, |Y x| ^ (4:ℝ) ∂uniform K) ^ (1/(4:ℝ)) ≤ 1000 := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h₁ (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1000)]
    norm_num
  have h₄ : (∫ x, |Y x| * f x ∂uniform K) ≤ 1000 * (1-ratioMass K T)^(3/4:ℝ) := by
    rw [show (1:ℝ)/(4/3) = 3/4 by norm_num] at hl
    exact hl.trans (mul_le_mul h₃ (Real.rpow_le_rpow
      (integral_nonneg fun _ => Real.rpow_nonneg (ht.lo _) _) h₂ (by norm_num))
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (ht.lo _) _) _) (by norm_num))
  have h₅ := corr_raw h.body i hc he
  have hd := sub_pos.mpr (loss_lt_one h.body)
  rw [int_on_body h.body hq,int_on_body h.body hq,abs_mul,abs_of_pos hd] at h₅
  apply (mul_le_mul_iff_right₀ hd).mp
  unfold f at h₄
  linarith only [h₅,mul_le_mul_of_nonneg_left h₄ hd.le]

end Midpoint
