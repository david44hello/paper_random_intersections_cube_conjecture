-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Poincare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

theorem intM {f : ℝ → ℝ} (h : Continuous f) : Integrable f marginal :=
  (h.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc).smul_measure (by finiteness)

theorem aeI : ∀ᵐ t ∂marginal, t ∈ Icc (-1:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Icc).filter_mono (Measure.ae_smul_measure_le _)

theorem int_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Integrable g marginal) :
    Integrable (fun t => g t * f t) marginal := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hf.norm.continuousOn
  exact hg.mul_bdd (c := B) hf.aestronglyMeasurable
    (aeI.mono fun t ht => hB (mem_image_of_mem _ ht))

/-- FTC across finitely many corners. The derivative only needs to be
integrable. The primitive need not be differentiable at a corner. -/
theorem ftc {P F : ℝ → ℝ} (hp : Continuous P) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable F volume a b) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt P (F t) t) :
    (∫ t in a..b, F t) = P b - P a := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hp.continuousOn
      (fun t ht => hd t ht (Finset.notMem_empty _)) hf
  | @insert c s _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have il : IntervalIntegrable F volume a c :=
        hf.mono_set (by rw [uIcc_of_le hab,uIcc_of_le hc.1.le];exact Icc_subset_Icc_right hc.2.le)
      have ir : IntervalIntegrable F volume c b :=
        hf.mono_set (by rw [uIcc_of_le hab,uIcc_of_le hc.2.le];exact Icc_subset_Icc_left hc.1.le)
      have hl := ih hc.1.le il fun t ht h => hd t ⟨ht.1, ht.2.trans hc.2⟩
        (by simp [ht.2.ne, h])
      have hr := ih hc.2.le ir fun t ht h => hd t ⟨hc.1.trans ht.1, ht.2⟩
        (by simp [ht.1.ne', h])
      rw [← intervalIntegral.integral_add_adjacent_intervals il ir,hl,hr]; ring
    · exact ih hab hf fun t ht h => hd t ht
        (by simp [show t ≠ c by rintro rfl; contradiction, h])

/-- Multiply the weighted derivative by this coefficient to get
(sign(t) - t) times the ordinary derivative. -/
def coef (t : ℝ) := if t < 0 then -1/(1-t) else 1/(1+t)

theorem coef_le (t : ℝ) : |coef t| ≤ 1 := by
  unfold coef
  split
  · rw [abs_div,abs_of_pos (by linarith : 0 < 1-t),div_le_iff₀ (by linarith)]
    norm_num; linarith
  · rw [abs_div,abs_of_pos (by linarith : 0 < 1+t),div_le_iff₀ (by linarith)]
    norm_num; linarith

theorem meas_coef : Measurable coef := by
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop) (by fun_prop)

theorem coef_mul {t c : ℝ} (hc : c = -1 ∧ t < 0 ∨ c = 1 ∧ 0 < t) :
    coef t * (1-t^2) = c-t := by
  rcases hc with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · rw [coef,ite_eq_left ht]; have : 1-t ≠ 0 := by linarith
    field_simp; ring
  · rw [coef,ite_eq_right ht.not_gt]; have : 1+t ≠ 0 := by linarith
    field_simp; ring

/-- A bilinear identity allows averaging the one-dimensional proof in
each argument separately, with no differentiation under the integral sign. -/
def Polar (h v k w : ℝ → ℝ) : Prop :=
  (∫ t, h t * k t ∂marginal) = (∫ t, v t * k t ∂marginal) + ∫ t, w t * h t ∂marginal

theorem Polar.symm {h v k w : ℝ → ℝ} (hp : Polar h v k w) : Polar k w h v := by
  unfold Polar at *
  rw [add_comm,← hp]
  simp only [mul_comm]

structure Fiber (s : Finset ℝ) (h v : ℝ → ℝ) : Prop where
  cont : Continuous h
  zero : h 0 = 0
  int : Integrable v marginal
  diff : ∀ t ∈ Ioo (-1:ℝ) 1, t ∉ s → ∃ d, HasDerivAt h d t ∧ v t = coef t * ((1-t^2) * d)

theorem polar {s : Finset ℝ} {h v k w : ℝ → ℝ} (hu : Fiber s h v) (hz : Fiber s k w) :
    Polar h v k w := by
  let G := fun t => v t * k t + w t * h t - h t * k t
  have hg : Integrable G marginal := ((int_mul hz.cont hu.int).add
    (int_mul hu.cont hz.int)).sub (intM (hu.cont.mul hz.cont))
  have hI : IntervalIntegrable G volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    rw [marginal,integrable_smul_measure (by norm_num) (by finiteness)] at hg
    exact hg
  let P := fun c t => (c-t) * h t * k t
  have cp (c) : Continuous (P c) := ((continuous_const.sub continuous_id').mul hu.cont).mul hz.cont
  have hd {c t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hn : t ∉ s)
      (hc : c = -1 ∧ t < 0 ∨ c = 1 ∧ 0 < t) : HasDerivAt (P c) (G t) t := by
    obtain ⟨d,h₁,he⟩ := hu.diff t ht hn
    obtain ⟨e,h₂,hf⟩ := hz.diff t ht hn
    convert! ((((hasDerivAt_id' t).const_sub c).mul h₁).mul h₂) using 1
    simp only [G,he,hf,← mul_assoc,coef_mul hc,Pi.mul_apply]
    ring
  have il : IntervalIntegrable G volume (-1) 0 :=
    hI.mono_set (by norm_num [uIcc]; exact Icc_subset_Icc_right (by norm_num))
  have ir : IntervalIntegrable G volume 0 1 :=
    hI.mono_set (by norm_num [uIcc]; exact Icc_subset_Icc_left (by norm_num))
  have h₁ := ftc (cp (-1)) (by norm_num) il s fun t ht hn =>
    hd ⟨ht.1,by linarith [ht.2]⟩ hn (.inl ⟨rfl,ht.2⟩)
  have h₂ := ftc (cp 1) (by norm_num) ir s fun t ht hn =>
    hd ⟨by linarith [ht.1],ht.2⟩ hn (.inr ⟨rfl,ht.1⟩)
  have hh : (∫ t, G t ∂marginal) = 0 := by
    rw [marginal,integral_smul_measure,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals il ir,h₁,h₂]
    simp [P,hu.zero]
  unfold G at hh
  rw [integral_sub (f := fun t => v t * k t + w t * h t) (g := fun t => h t * k t)
    ((int_mul hz.cont hu.int).add (int_mul hu.cont hz.int))
    (intM (hu.cont.mul hz.cont)),integral_add (int_mul hz.cont hu.int) (int_mul hu.cont hz.int)] at hh
  exact (sub_eq_zero.mp hh).symm

end Direct
end Face
end CubeLocal
