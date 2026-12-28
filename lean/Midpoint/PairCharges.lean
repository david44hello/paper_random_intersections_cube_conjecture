-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ConditionOnBase

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {a m κ ε δ : ℝ}

def pairedMean (F : Space n × Space n → ℝ) (s : Space n) :=
  ∫ z, F (cubePair (s,z)) ∂Face.μ n

theorem pairedMean_expected {F : Space n × Space n → ℝ} (h : BTest F) :
    Expected (centers n) (pairedMean F) (∫ p, F p ∂onPair n) := by
  have hi := (h.comp cubePair_cont.measurable).int (μ := (centers n).prod (Face.μ n))
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans (transfer (cubePair_preserving n) h.meas)⟩

def badPairCost (K : Set (Space n)) (i : Fin n) (κ : ℝ) (s : Space n) :=
  (badMidpoints (B K i) κ).indicator
    (fun s => ∫ z, bothErrors (meanLength K i) (leftB K i s z) (rightB K i s z) ∂Face.μ n) s

def chargePair (K : Set (Space n)) (i : Fin n) (κ : ℝ) (p : Space n × Space n) :=
  (mid ⁻¹' badMidpoints (B K i) κ).indicator
    (fun p => B K i p.1 * lengthError K i p.1 * B K i p.2) p

theorem badMidpoints_meas (hK : Inside K) (i : Fin n) (κ : ℝ) :
    MeasurableSet (badMidpoints (B K i) κ) :=
  measurableSet_lt measurable_const (unit_average (unit_complement (B_unit hK i))).meas

theorem charge_test (hK : Inside K) (i : Fin n) (κ : ℝ) : UnitTest (chargePair K i κ) :=
  ((((B_unit hK i).mul (lengthError_unit hK i)).comp measurable_fst).mul
    ((B_unit hK i).comp measurable_snd)).mask
      (mid_continuous.measurable (badMidpoints_meas hK i κ))

theorem charge_integral (hK : Inside K) (i : Fin n) (κ : ℝ) :
    (∫ p, chargePair K i κ p ∂onPair n) = badCost (B K i) (lengthError K i) κ := by
  unfold chargePair
  rw [integral_indicator (mid_continuous.measurable (badMidpoints_meas hK i κ))]
  rfl

theorem badPairCost_expected (hK : Inside K) (i : Fin n) (κ : ℝ) :
    Expected (centers n) (badPairCost K i κ) (2*badCost (B K i) (lengthError K i) κ) := by
  let J := chargePair K i κ
  let F := fun p => J p + J (Prod.swap p)
  have h := charge_test hK i κ
  have hF : BTest F := h.bdd.add (h.bdd.comp measurable_swap)
  have he : (∫ p, F p ∂onPair n) = 2*badCost (B K i) (lengthError K i) κ := by
    have hj : Integrable J (onPair n) := h.int
    have hh : (∫ p, J (Prod.swap p) ∂onPair n) = ∫ p, J p ∂onPair n := integral_prod_swap J
    unfold F
    rw [integral_add hj (h.comp measurable_swap).int, hh]
    unfold J; rw [charge_integral hK]; ring
  have hh : badPairCost K i κ = pairedMean F := by
    funext s
    have hp (z : Space n) : mid (Prod.swap (cubePair (s,z))) = s := by
      have h₀ := mid_cubePair (s,z)
      calc
        _ = mid (cubePair (s,z)) := by simp [mid,add_comm]
        _ = s := h₀
    unfold badPairCost pairedMean F J chargePair
    by_cases hs : s ∈ badMidpoints (B K i) κ
    · rw [indicator_of_mem hs]
      apply integral_congr_ae
      filter_upwards with z
      simp only [mem_preimage,indicator,mid_cubePair,hp,hs,ite_true,Prod.fst_swap,Prod.snd_swap,
        bothErrors,leftB,rightB,lengthError]
      simp only [cubePair]
      ring
    rw [indicator_of_notMem hs]
    simp [indicator,mid_cubePair,hp,hs]
  rw [hh,← he]
  exact pairedMean_expected hF

def basePay (K : Set (Space n)) (i : Fin n) (a δ ε : ℝ) (s : Space n) :=
  conditionalPay (Face.μ n) a δ ε (meanLength K i) (leftB K i s) (rightB K i s)

theorem basePay_le (hK : Inside K) (i : Fin n) (hs : MixSizes δ ε κ)
    (ha : 0 < a) (hp : loss K ≤ δ/2) :
    ∀ᵐ s ∂centers n, basePay K i a δ ε s - badFactor a δ * badPairCost K i κ s ≤ actualGain K i s := by
  have hj := ((refresh_preserving (μ := triangular) i).integrable_comp
    (pivotGainAt_meas hK.body i).aestronglyMeasurable).mpr (pivotGainAt_int hK.body i).1
  filter_upwards [hj.prod_right_ae] with s h₀
  have ht := section_mix hK i s
  have hi : Integrable (mixPivot (Face.μ n) (lineAt K i s)) triangular := by
    rw [show mixPivot (Face.μ n) (lineAt K i s) = _ from funext (mixPivot_at hK.body i s)]
    exact h₀
  rw [badPairCost]
  by_cases hb : s ∈ badMidpoints (B K i) κ
  · rw [indicator_of_mem hb]
    have hm : meanLength K i ∈ Icc (1-δ/2) 1 :=
      ⟨(sub_le_sub_left hp _).trans (meanLength_range hK i).1,(meanLength_range hK i).2⟩
    exact (sub_nonpos.mpr (conditional_upper hs ha hm ht.left ht.right (Face.μ n))).trans
      (totalGain_nonneg ht)
  rw [indicator_of_notMem hb,mul_zero,sub_zero]
  exact conditional_lower (base_reliable hK i hb) ht hs (meanLength_mem hK i) a hi
    (base_reflect hK i s (longDev_meas _ _))

theorem basePay_int (hK : Inside K) (i : Fin n) (a δ ε : ℝ) :
    Integrable (basePay K i a δ ε) (centers n) := by
  have hb := (B_unit hK i).comp (measurable_fst (α := Space n) (β := Space n))
  have hc := (B_unit hK i).comp (measurable_snd (α := Space n) (β := Space n))
  have hm := meanLength_mem hK i
  have ht := pairedMean_expected (stepPay_bdd hb hc hm a δ ε)
  have hv := longDev_bdd (B_unit hK i) hm δ
  have he := (hv.comp (show Measurable (fun p : Space n × Space n => p.1+offset p.1 p.2) by
    unfold offset; fun_prop)).avg (Face.μ n)
  exact ht.1.sub (he.sq.int.const_mul _)

theorem basePay_total (hK : Inside K) (i : Fin n) (hs : MixSizes δ ε κ)
    (ha : 0 < a) (hp : loss K ≤ δ/2) :
    (∫ s, basePay K i a δ ε s ∂centers n) -
      badFactor a δ * (2*badCost (B K i) (lengthError K i) κ) ≤
        varianceGain K i + 2 * infoGain K i := by
  have ht := badPairCost_expected hK i κ
  have hv := actualGain_expected hK i
  have hu := basePay_int hK i a δ ε
  rw [← ht.2, ← hv.2,← integral_const_mul,← integral_sub hu (ht.1.const_mul _)]
  exact integral_mono_ae (hu.sub (ht.1.const_mul _)) hv.1 (basePay_le hK i hs ha hp)

end Midpoint
