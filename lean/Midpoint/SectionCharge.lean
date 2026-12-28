-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BoxTail
public import Midpoint.SliceBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

def meanLength (K : Set (Space n)) (i : Fin n) := ∫ x, B K i x ∂uniform K
def lengthError (K : Set (Space n)) (i : Fin n) (x : Space n) :=
  (B K i x - meanLength K i)^2

def badVariance (K : Set (Space n)) (κ : ℝ) (i : Fin n) :=
  badCost (B K i) (lengthError K i) κ / (1-loss K)^2

theorem length_mean_sq (hK : Inside K) (i : Fin n) :
    (∫ x, B K i x ^ 2 ∂Face.μ n) = (1-loss K) * meanLength K i := by
  have h := average_line hK.body.compact.measurableSet i (B_unit hK i).meas
    (B_unit hK i).int (B_update K i)
  rw [int_on_body hK.body hK.sub,retention_inside hK] at h
  simpa only [sq,meanLength] using h.symm

theorem meanLength_range (hK : Inside K) (i : Fin n) :
    1-loss K ≤ meanLength K i ∧ meanLength K i ≤ 1 := by
  have := uniform_prob hK.body
  constructor
  · have ht := mean_sq_le (B_L2 hK (ν := Face.μ n) i)
    rw [length_mean_sq hK,B_mean hK,sq] at ht
    exact (mul_le_mul_iff_right₀ (sub_pos.mpr (loss_lt_one hK.body))).mp ht
  simpa [meanLength] using integral_mono ((B_unit hK i).int (μ := uniform K))
    (integrable_const _) (B_unit hK i).hi

theorem lengthError_unit (hK : Inside K) (i : Fin n) : UnitTest (lengthError K i) := by
  refine ⟨((B_unit hK i).meas.sub_const _).pow_const _,fun _ => sq_nonneg _,?_⟩
  intro x
  have he := meanLength_range hK i
  have hb := hK.range i x
  unfold lengthError
  exact (sq_le_one_iff_abs_le_one _).mpr
    (abs_le.mpr ⟨by linarith [hb.1],by linarith [loss_lt_one hK.body,hb.2]⟩)

theorem lengthError_mean (hK : Inside K) (i : Fin n) :
    (∫ x, B K i x * lengthError K i x ∂Face.μ n) / (1-loss K) =
      variance (uniform K) (B K i) := by
  have he := lengthError_unit hK i
  have h := average_line hK.body.compact.measurableSet i he.meas he.int
    (by intro x t; rw [lengthError,B_update]; rfl)
  rw [int_on_body hK.body hK.sub,retention_inside hK] at h
  rw [← h,mul_div_cancel_left₀ _ (sub_pos.mpr (loss_lt_one hK.body)).ne']
  rfl

theorem sum_badVariance {κ ξ u : ℝ} (hK : Inside K)
    (h : ∀ i : Fin n, badVariance K κ i ≤
      ξ*((∫ x, B K i x * lengthError K i x ∂Face.μ n)/(1-loss K)) + u) :
    (∑ i, badVariance K κ i) ≤ ξ * V K + n * u := by
  simp_rw [lengthError_mean hK] at h
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,V]

/-- Section 10 comparison, proved by `section_comparison` in MixtureComparison.lean.
The exceptional term charges the squared error of the sampled section length
only on bad base midpoints. -/
def SectionComparison : Prop :=
  ∃ r a C κ : ℝ, 0 < r ∧ 0 < a ∧ 0 < C ∧ 0 < κ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Inside K → loss K ≤ r →
      a * V K - C * (∑ i, badVariance K κ i) ≤ deficit K

theorem bound_from_section (h : SectionComparison) {j : ℕ} (hb : BadEstimate j) :
    ExceptionalBound j := by
  obtain ⟨r,a,C,κ,hr,ha,hc,hk,main⟩ := h
  let ξ := a/(2*C)
  have hx : 0 < ξ := by unfold ξ; positivity
  obtain ⟨D,hD,hd⟩ := hb κ ξ hk hx
  refine ⟨min r (1/2),a/2,C*D,by positivity,by positivity,by positivity,?_⟩
  intro n hn K hK hq hu hp
  have hi : Inside K := ⟨hK,hq,hu⟩
  obtain ⟨hp₁,hp₂⟩ := le_min_iff.mp hp
  have he := sum_badVariance (κ := κ) (ξ := ξ) (u := D*loss K^j) hi
    (fun i => hd n K hi hp₂ i _ (lengthError_unit hi i))
  refine le_trans ?_ (main n hn K hi hp₁)
  have hh := mul_le_mul_of_nonneg_left he hc.le
  rw [mul_add,← mul_assoc C ξ,show C*ξ = a/2 by unfold ξ; field_simp] at hh
  linarith only [hh]

theorem box_from_section (h : SectionComparison) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
      Body K → K ⊆ cube n → unconditional K →
      ∀ τ : Space n, (∀ j, 0 ≤ τ j ∧ τ j < 1) →
      (∑ j, τ j * L (τ j)) ≤ ε →
      Icc (fun j => -1 + τ j) (fun j => 1 - τ j) ⊆ K → a * V K ≤ deficit K := by
  obtain ⟨r,a,C,κ,hr,ha,hc,hk,main⟩ := h
  let ξ := a/(2*C)
  have hx : 0 < ξ := by unfold ξ; positivity
  refine ⟨a/2,min r (min (1/2) (κ*ξ/8)),by positivity,by positivity,?_⟩
  intro n hn K hK hq hu τ ht hs hbox
  have hi : Inside K := ⟨hK,hq,hu⟩
  have hf : FitsBox K τ := ⟨ht,hbox⟩
  simp_rw [← D_eq] at hs
  obtain ⟨hr',h'⟩ := le_min_iff.mp hs
  obtain ⟨hp,he⟩ := le_min_iff.mp h'
  have hl := hf.loss_le hi
  have hh := sum_badVariance (κ := κ) (ξ := ξ) (u := 0) hi
    (fun i => (box_bad hk hx hf hi (hl.trans hp) he i (lengthError_unit hi i)).trans_eq
      (add_zero _).symm)
  rw [mul_zero,add_zero] at hh
  have he' := mul_le_mul_of_nonneg_left hh hc.le
  rw [← mul_assoc C ξ,show C*ξ = a/2 by unfold ξ; field_simp] at he'
  exact le_trans (by linarith only [he']) (main n hn K hi (hl.trans hr'))

theorem mixtures_from_section (h : SectionComparison) : Mixtures :=
  mixtures_of_bounds slice_bound (bound_from_section h bad_four) (box_from_section h)

theorem quartiles_from_section (h : SectionComparison) : Quartiles :=
  quartiles_of_bounds slice_bound (bound_from_section h bad_four)

theorem higher_from_section (h : SectionComparison) : HigherMomentRange :=
  higher_of_bounds slice_bound (bound_from_section h bad_ten)

end Midpoint
