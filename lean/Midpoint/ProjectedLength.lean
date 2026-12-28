-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SignedContraction
public import Midpoint.External.KLS.Product

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped ENNReal
variable {n : ℕ} {K : Set (Space n)}

theorem midpoint_mass {A B C : Set (Space n)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (hm : ∀ x ∈ A, ∀ y ∈ B, (1/2:ℝ) • x + (1/2:ℝ) • y ∈ C) :
    (Face.μ n).real A * (Face.μ n).real B ≤ ((Face.μ n).real C)^2 := by
  have hq := cube_body n
  have hs := hq.compact.measurableSet
  have he := FunctionalInequalities.Analysis.midpoint_volume (hs.inter ha) (hs.inter hb)
    (hs.inter hc) (fun x hx y hy =>
      ⟨hq.convex hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num),hm x hx.2 y hy.2⟩)
  have hf : volume (cube n ∩ C) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hq.compact.measure_lt_top)
  have ht := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at ht
  have h := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg] at h
  rw [cube_measureReal ha,cube_measureReal hb,cube_measureReal hc,div_mul_div_comm,div_pow,← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

theorem B_tip (hK : Inside K) (i : Fin n) {x : Space n} (hx : 0 < B K i x) :
    Function.update x i (B K i x) ∈ K := by
  obtain ⟨hb,h⟩ := hK.shape i x
  rcases h with h|h
  · exact (hx.ne' h.2).elim
  change B K i x ∈ lineSet K i x
  rw [h]
  exact right_mem_Icc.mpr (neg_le_self hb.1)

theorem B_upper (hK : Inside K) (i : Fin n) (x : Space n) {t : ℝ}
    (ht : Function.update x i t ∈ K) : t ≤ B K i x := by
  change t ∈ lineSet K i x at ht
  rcases (hK.shape i x).2 with h|h
  · rw [h.1] at ht; exact ht.elim
  rw [h] at ht
  exact ht.2

theorem B_midpoint (hK : Inside K) (i : Fin n) {x y : Space n}
    (hx : 0 < B K i x) (hy : 0 < B K i y) :
    (B K i x + B K i y)/2 ≤ B K i ((1/2:ℝ) • x + (1/2:ℝ) • y) := by
  have he : Function.update ((1/2:ℝ) • x + (1/2:ℝ) • y) i ((B K i x+B K i y)/2) =
      (1/2:ℝ) • Function.update x i (B K i x) + (1/2:ℝ) • Function.update y i (B K i y) := by
    ext j
    by_cases h : j=i
    · subst j; simp; ring
    simp [h]
  apply B_upper hK
  rw [he]
  exact hK.body.convex (B_tip hK i hx) (B_tip hK i hy) (by norm_num) (by norm_num) (by norm_num)

theorem B_midpoint_mass (hK : Inside K) (i : Fin n) :
    (Face.μ n).real {x | 0 < B K i x} * (Face.μ n).real {x | 1/2 ≤ B K i x} ≤
      ((Face.μ n).real {x | 1/4 ≤ B K i x})^2 := by
  have hm := B_meas hK.body i
  refine midpoint_mass (measurableSet_lt measurable_const hm)
    (measurableSet_le measurable_const hm) (measurableSet_le measurable_const hm) ?_
  intro x hx y hy
  change 0 < B K i x at hx
  change 1/2 ≤ B K i y at hy
  exact le_trans (by linarith) (B_midpoint hK i hx (show 0 < B K i y by linarith))

theorem B_lower_mass (hK : Inside K) (i : Fin n) {δ : ℝ} (_hd : 0 < δ) :
    δ * (Face.μ n).real {x | B K i x < 1-δ} ≤ loss K := by
  rw [← B_complement hK i]
  have ht := unit_complement (B_unit hK i)
  apply subcost ht.int ht.lo (measurableSet_lt (B_meas hK.body i) measurable_const)
  intro x hx
  change B K i x < 1-δ at hx
  linarith

theorem very_short (hK : Inside K) (hp : loss K ≤ 1/4) (i : Fin n) :
    (Face.μ n).real {x | 0 < B K i x ∧ B K i x < 1/2} ≤
      4 * (Face.μ n).real {x | 1/4 ≤ B K i x ∧ B K i x < 1/2} := by
  let S := {x | 0 < B K i x}
  let T := {x | 1/2 ≤ B K i x}
  let U := {x | 1/4 ≤ B K i x}
  have hm : MeasurableSet T := measurableSet_le measurable_const (B_meas hK.body i)
  have h₁ : T ⊆ U := fun x hx => le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) hx
  have h₂ : U ⊆ S := fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hx
  have hl : 1/2 ≤ (Face.μ n).real T := by
    have hh := B_lower_mass hK i (by norm_num : (0:ℝ) < 1/2)
    rw [show {x | B K i x < 1-(1:ℝ)/2} = Tᶜ by
          ext x; simp only [T,mem_ofPred_eq,mem_compl_iff,not_le]; norm_num,
        measureReal_compl hm,probReal_univ] at hh
    linarith
  rw [show {x | 0 < B K i x ∧ B K i x < 1/2} = S \ T by ext; simp [S,T],
    show {x | 1/4 ≤ B K i x ∧ B K i x < 1/2} = U \ T by ext; simp [U,T],
    measureReal_sdiff (h₁.trans h₂) hm,measureReal_sdiff h₁ hm]
  have h₃ := measureReal_mono (μ := Face.μ n) h₁
  have h₄ := measureReal_mono (μ := Face.μ n) (h₁.trans h₂)
  have h₅ : (Face.μ n).real U + (Face.μ n).real T ≤ 2 := by
    linarith [show (Face.μ n).real U ≤ 1 from measureReal_le_one,
      show (Face.μ n).real T ≤ 1 from measureReal_le_one]
  have h₆ : (Face.μ n).real S * (Face.μ n).real T ≤ ((Face.μ n).real U)^2 :=
    B_midpoint_mass hK i
  nlinarith only [h₆,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h₄),
    mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr h₃)]

end Midpoint
