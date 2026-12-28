-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CenteredIdentity
public import Midpoint.PowerAbsorb

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

/-- The remaining weighted determinant estimate, including the scalar logarithm. -/
def WeightedRemainder (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ H : Set (Space n), Body H → H ⊆ cube n →
    |(1-loss H) * G H - firstOrder H| ≤ C * (D (loss H))^2

/-- The required two bounds on the second moment of the rejected fraction. -/
def RejectionPowers : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Body K → K ⊆ cube n → 0 < loss K → loss K ≤ 1/2 →
    rejectedSecond K ≤ 4 * loss K ^ (4/3:ℝ) ∧
    (unconditional K → rejectedSecond K ≤ 4 * loss K ^ (8/5:ℝ))

theorem weighted_pointwise (hn : 2 ≤ n) (hK : Body K) (hq : K ⊆ cube n)
    {C : ℝ} (hC : 2 ≤ C) (hw : WeightedRemainder C) :
    ∀ᵐ s ∂centers n, |weightedG K s - fiberScore K s| ≤ C * (D (rejected K s))^2 := by
  filter_upwards [positive_fiber_ae hK hq] with s hs
  by_cases h : R₂ K s = 0
  · rw [weightedG,h,zero_mul,fiberScore_empty hK s h,rejected,h]
    norm_num [D]
    exact hC
  obtain ⟨hb,he⟩ := fiber_rescale hK hq (hs h)
  have hl := hw n hn _ hb inter_subset_left
  rw [← rejected_eq hK,← he] at hl
  simpa only [weightedG,fiberScore,rejected,sub_sub_cancel] using hl

theorem weighted_remainder_avg (hn : 2 ≤ n) (hpos : 0 < loss K) (hK : Body K) (hq : K ⊆ cube n)
    {C : ℝ} (hC : 2 ≤ C) (hw : WeightedRemainder C) :
    |(1-loss K)^2 * meanG K - (∫ z, failedScore K z ∂(Face.μ n).prod (Face.μ n))| ≤
      C * (loss K ^ 2 + rejectedSecond K) * L (loss K)^2 := by
  obtain ⟨hi,he⟩ := weightedG_avg (by omega) hK hq
  obtain ⟨hj,hf⟩ := fiberScore_avg hK
  rw [← he,← hf,← integral_sub hi hj,← Real.norm_eq_abs]
  let p := loss K
  have h₀ : 0 ≤ p := loss_nonneg hq
  have h₁ : p ≤ 1 := (loss_lt_one hK).le
  have hc : 0 ≤ C := by linarith
  let B := fun s => C * (p^2 + rejected K s ^ 2) * L p ^ 2
  have hb : Integrable B (centers n) :=
    (((integrable_const _).add (rejected_sq_int hK)).const_mul _).mul_const _
  have hB : (∫ s, B s ∂centers n) = C * (p^2+rejectedSecond K)*L p^2 := by
    unfold B
    rw [integral_mul_const,integral_const_mul,
      integral_add (integrable_const _) (rejected_sq_int hK),integral_const,probReal_univ,one_smul]
    rfl
  refine le_trans (norm_integral_le_of_norm_le hb ?_) hB.le
  filter_upwards [weighted_pointwise hn hK hq hC hw] with s hs
  rw [Real.norm_eq_abs]
  refine hs.trans ?_
  obtain ⟨h₂,h₃⟩ := rejected_range K s
  unfold B
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases le_total (rejected K s) p with h | h
  · refine (pow_le_pow_left₀ (D_nonneg h₂ h₃) (D_mono h₂ h h₁) 2).trans ?_
    rw [D_eq,mul_pow]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hp : 0 < p := hpos
  have hl : L (rejected K s) ≤ L p := by
    have h' := hp.trans_le h
    rw [L,L,ite_eq_right h'.ne',ite_eq_right hp.ne']
    exact Real.log_le_log (by positivity) (by gcongr)
  have hl₀ : 0 ≤ L (rejected K s) := zero_le_one.trans (L_pos (hp.trans_le h) h₃)
  rw [D_eq,mul_pow]
  exact mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) (pow_le_pow_left₀ hl₀ hl 2)
    (sq_nonneg _) (by positivity)

theorem expansion_one (hn : 2 ≤ n) (hK : Body K) (hq : K ⊆ cube n)
    (hp : 0 < loss K) (hp' : loss K ≤ 1/2)
    {C β : ℝ} (hC : 2 ≤ C) (hw : WeightedRemainder C)
    (hβ : β ≤ 2) (hr : rejectedSecond K ≤ 4 * loss K ^ β) :
    |deficit K - 2*M K/(1-loss K)| ≤
      (4*(7*C+34)) * loss K^β * L (loss K)^2 := by
  let p := loss K
  let d := 1-p
  let T := p^β * L p^2
  have hp₀ : 0 < p := hp
  have hp₁ : p ≤ 1 := (loss_lt_one hK).le
  have hd : 1/2 ≤ d := by unfold d p; linarith
  have hd' : 0 < d := by linarith
  have hd₁ : d ≤ 1 := sub_le_self 1 hp₀.le
  have hc : 0 ≤ C := by linarith
  have hl := L_pos hp₀ hp₁
  have hpβ : p^2 ≤ p^β := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge hp₀ hp₁ hβ
  have he : p^2 * L p ^ 2 ≤ T := mul_le_mul_of_nonneg_right hpβ (sq_nonneg _)
  have he' : p^2 ≤ T := (le_mul_of_one_le_right (sq_nonneg p) (one_le_pow₀ hl)).trans he
  have hA : |2*d*(d*G K-firstOrder K)| ≤ 2*C*T := by
    have h := hw n hn K hK hq
    rw [D_eq,mul_pow] at h
    rw [abs_mul,abs_of_pos (show 0 < 2*d by positivity)]
    have h' := h.trans (mul_le_mul_of_nonneg_left he hc)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hd₁).trans h')
      (by norm_num)
  have hB : |d^2 * meanG K - (∫ z, failedScore K z ∂(Face.μ n).prod (Face.μ n))| ≤
      5*C*T := by
    refine (weighted_remainder_avg hn hp hK hq hC hw).trans ?_
    have hh : p^2+rejectedSecond K ≤ 5*p^β := by unfold p at *; linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc)
      (sq_nonneg (L p))).trans_eq (by unfold T; ring)
  have hmass : (Face.μ n).real Kᶜ = p := by
    rw [measureReal_compl hK.compact.measurableSet,probReal_univ,mass_loss hK hq,sub_sub_cancel]
  have hX : |∫ z, centeredScore Kᶜ z ∂(Face.μ n).prod (Face.μ n)| ≤ 32*T := by
    have h := centeredScore_bound hK.compact.measurableSet.compl (hmass.symm ▸ hp₀)
    rw [hmass] at h
    have hh : Real.log (1/p) ≤ L p ^ 2 := by
      have hl' : Real.log (1/p) = L p - 1 := by
        rw [L,ite_eq_right hp₀.ne',Real.log_div (Real.exp_pos _).ne' hp₀.ne',
          Real.log_exp,one_div,Real.log_inv]
        ring
      nlinarith
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans he) (by norm_num)
  rw [centered_failure hK hq] at hB
  have hf : |d^2 * (deficit K - 2*M K/d)| ≤ (7*C+34)*T := by
    rw [show d^2 * (deficit K - 2*M K/d) =
      2*d*(d*G K-firstOrder K) - (d^2*meanG K - (2*d*(firstOrder K-M K) -
      (∫ z, centeredScore Kᶜ z ∂(Face.μ n).prod (Face.μ n)) - 2*p^2)) +
      (∫ z, centeredScore Kᶜ z ∂(Face.μ n).prod (Face.μ n)) + 2*p^2 by
        unfold deficit; field_simp; ring]
    unfold d p at *
    rw [abs_le] at hA hB hX ⊢
    constructor <;> linarith [sq_nonneg (loss K)]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hf
  have h : 1/4 ≤ d^2 := by nlinarith
  change |deficit K-2*M K/d| ≤ _
  have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (deficit K-2*M K/d))
  unfold T p at hf
  linarith

theorem expansion_of_bounds {C : ℝ} (hC : 2 ≤ C) (hw : WeightedRemainder C)
    (hr : RejectionPowers) : Expansion := by
  refine ⟨4*(7*C+34),by linarith,?_⟩
  intro n hn K hK hq hp'
  by_cases he : K = cube n
  · subst K
    have hb : parallelotope (cube n) := ⟨LinearEquiv.refl ℝ _,(image_id' _).symm⟩
    have hp : loss (cube n) = 0 := by rw [loss,cube_vol,div_self (by positivity),sub_self]
    have hm : M (cube n) = 0 := by simp [M]
    rw [deficit_parallelotope hb,hm,hp]
    simp [L]
  have hp := loss_pos hK hq he
  obtain ⟨h₁,h₂⟩ := hr n hn K hK hq hp hp'
  exact ⟨expansion_one hn hK hq hp hp' hC hw (by norm_num) h₁,
    fun hu => expansion_one hn hK hq hp hp' hC hw (by norm_num) (h₂ hu)⟩

end Midpoint
