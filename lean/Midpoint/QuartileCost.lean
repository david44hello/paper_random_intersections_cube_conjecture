-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Resampling

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {n : ℕ} {K : Set (Space n)}

theorem subcost [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (h₀ : ∀ x, 0 ≤ f x) {S : Set α} (hs : MeasurableSet S) {c : ℝ}
    (h : ∀ x ∈ S, c ≤ f x) :
    c * μ.real S ≤ ∫ x, f x ∂μ :=
  (setIntegral_ge_of_const_le_real hs (measure_ne_top _ _) h hf.integrableOn).trans
    (setIntegral_le_integral hf (ae_of_all _ h₀))

theorem mean_sq_le [IsProbabilityMeasure μ] {f : α → ℝ} (hi : MemLp f 2 μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  have h := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub hi] at h
  exact sub_nonneg.mp h

theorem deviation_sq [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hi : MemLp f 2 μ) {t : ℝ}
    (hl : 1/8 ≤ μ.real {x | f x ≤ t}) (hr : 1/8 ≤ μ.real {x | t ≤ f x}) :
    (∫ x, (f x - t)^2 ∂μ) ≤ 9 * variance μ f := by
  let m := ∫ x, f x ∂μ
  have hs : Integrable (fun x => (f x - m)^2) μ :=
    (hi.sub (memLp_const m)).integrable_sq
  have h : (m - t)^2 * (1/8) ≤ variance μ f := by
    rcases le_total m t with h | h
    · refine (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans
        (subcost hs (fun _ => sq_nonneg _) (measurableSet_le measurable_const hf) ?_)
      intro x hx
      change t ≤ f x at hx
      nlinarith
    · refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
        (subcost hs (fun _ => sq_nonneg _) (measurableSet_le hf measurable_const) ?_)
      intro x hx
      change f x ≤ t at hx
      nlinarith
  have ht := ProbabilityTheory.variance_sub_const (μ := μ) hf.aestronglyMeasurable t
  have hi' : MemLp (fun x => f x - t) 2 μ := hi.sub (memLp_const t)
  rw [ProbabilityTheory.variance_eq_sub hi', integral_sub (hi.integrable one_le_two)
    (integrable_const t),integral_const,probReal_univ,one_smul,
    ProbabilityTheory.variance_eq_integral hf.aemeasurable] at ht
  change (∫ x, (f x - t)^2 ∂μ) - (m-t)^2 = variance μ f at ht
  linarith

theorem mass_compare (hK : Inside K) {S : Set (Space n)} (hS : MeasurableSet S) :
    (Face.μ n).real S - loss K ≤ (uniform K).real S := by
  have := uniform_prob hK.body
  have h : (Face.μ n).real (S ∩ K) =
      (Face.μ n).real K * (uniform K).real S := by
    rw [Measure.real,← Measure.restrict_apply hS,cube_restrict hK.body hK.sub,smul_apply,
      smul_eq_mul,ENNReal.toReal_mul]
    rfl
  have hs := measureReal_inter_add_sdiff (μ := Face.μ n) (s := S)
    hK.body.compact.measurableSet
  have hle : (Face.μ n).real (S \ K) ≤ (Face.μ n).real Kᶜ :=
    measureReal_mono (fun _ hx => hx.2)
  rw [measureReal_compl hK.body.compact.measurableSet,probReal_univ,
    mass_loss hK.body hK.sub] at hle
  have hv : (Face.μ n).real (S ∩ K) ≤ (uniform K).real S := by
    rw [h]
    exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
  linarith

structure QuartileBox (K : Set (Space n)) (t : Space n) : Prop where
  range : ∀ i, t i ∈ Icc (1/2:ℝ) 1
  below : ∀ i, 1/4 ≤ (Face.μ n).real {x | B K i x ≤ t i}
  above : ∀ i, 3/4 ≤ (Face.μ n).real {x | t i ≤ B K i x}
  sq : ∀ i, (∫ x, (B K i x - t i)^2 ∂uniform K) ≤ 9 * variance (uniform K) (B K i)

theorem B_L2 (hK : Inside K) {ν : Measure (Space n)} [IsFiniteMeasure ν] (i : Fin n) :
    MemLp (B K i) 2 ν := by
  refine MemLp.of_bound (B_meas hK.body i).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hK.range i x).1]
  exact (hK.range i x).2

theorem choose_quartiles (hK : Inside K) (hp : loss K ≤ 1/8) :
    ∃ t, QuartileBox K t := by
  have := uniform_prob hK.body
  choose t ht hl hr using fun i => quartile_existence (Face.μ n) (B_meas hK.body i) (hK.range i)
  refine ⟨t,?_,hl,hr,?_⟩
  · intro i
    have hm := (B_L2 hK (ν := Face.μ n) i).integrable one_le_two
    have h := subcost ((integrable_const (1:ℝ)).sub hm)
      (fun x => sub_nonneg.mpr (hK.range i x).2)
      (measurableSet_le (B_meas hK.body i) (measurable_const (a := t i)))
      (c := 1 - t i) (fun _ hx => sub_le_sub_left hx _)
    simp only [Pi.sub_apply] at h
    rw [integral_sub (integrable_const _) hm,integral_const,probReal_univ,one_smul,B_mean hK] at h
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hl i) (sub_nonneg.mpr (ht i).2)],(ht i).2⟩
  · intro i
    refine deviation_sq (B_meas hK.body i) (B_L2 hK i) ?_ ?_
    · exact le_trans (by linarith [hl i]) (mass_compare hK (measurableSet_le
        (B_meas hK.body i) (measurable_const (a := t i))))
    · exact le_trans (by linarith [hr i]) (mass_compare hK (measurableSet_le
        (measurable_const (a := t i)) (B_meas hK.body i)))

end Midpoint
