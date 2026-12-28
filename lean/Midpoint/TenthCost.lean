-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.HigherPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {f g : Density n}

theorem pair_power_le (hf : UnitTest f) {q : ℝ} (hq : 1 ≤ q) :
    (∫ z, f z.1 ^ q ∂onPair n) ≤ ∫ x, f x ∂Face.μ n := by
  have he : (∫ z, f z.1 ^ q ∂onPair n) = ∫ x, f x ^ q ∂Face.μ n :=
    transfer measurePreserving_fst (hf.meas.pow_const _)
  rw [he]
  exact integral_mono (hf.rpow (zero_le_one.trans hq)).int hf.int fun x =>
    Real.rpow_le_self_of_le_one (hf.lo x) (hf.hi x) hq

theorem badCost_high (hf : UnitTest f) (hs : SignTest f) (hg : UnitTest g)
    {κ : ℝ} (hk : 0 < κ) :
    κ * badCost f g κ ≤
      (∫ x, f x*g x ∂Face.μ n)^(19/20:ℝ) * (∫ x, 1-f x ∂Face.μ n)^(1/2:ℝ) := by
  have ht := unit_complement hf
  have hu : SignTest (fun x => 1-f x) := fun x y h => by dsimp; rw [hs x y h]
  have ha := hf.mul hg
  have hb := higher_pair n _ _ ha ht hu
  rw [show qHigh⁻¹ = 19/20 by norm_num [qHigh],← one_div (2:ℝ)] at hb
  refine (badCost_pair hf hg hk).trans (hb.trans ?_)
  have h₁ := pair_power_le ha (by norm_num [qHigh] : 1 ≤ qHigh)
  have h₂ := pair_power_le ht (by norm_num : (1:ℝ) ≤ 2)
  exact mul_le_mul
    (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (ha.lo _) _) h₁ (by norm_num))
    (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (ht.lo _) _) h₂ (by norm_num))
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (ht.lo _) _) _)
    (Real.rpow_nonneg (integral_nonneg ha.lo) _)

theorem young_tenth {p a δ : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hδ : 0 < δ) :
    a^(19/20:ℝ) * p^(1/2:ℝ) ≤ δ*a + p^10/δ^19 := by
  have hy := Real.young_inequality_of_nonneg
    (show 0 ≤ (δ*a)^(19/20:ℝ) by positivity)
    (show 0 ≤ p^(1/2:ℝ) / δ^(19/20:ℝ) by positivity)
    (show Real.HolderConjugate (20/19) 20 from ⟨by norm_num,by norm_num,by norm_num⟩)
  rw [← Real.rpow_mul (by positivity),show (19/20:ℝ)*(20/19) = 1 by norm_num,Real.rpow_one,
    Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hp,← Real.rpow_mul hδ.le,
    show (1/2:ℝ)*20 = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    show (19/20:ℝ)*20 = ((19:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.mul_rpow hδ.le ha,
    show δ^(19/20:ℝ)*a^(19/20:ℝ)*(p^(1/2:ℝ)/δ^(19/20:ℝ)) =
      a^(19/20:ℝ)*p^(1/2:ℝ) by field_simp] at hy
  linarith [show 0 ≤ p^10/δ^19 by positivity,mul_nonneg hδ.le ha]

theorem bad_ten : BadEstimate 10 := by
  intro κ ξ hk hx
  let δ := κ*ξ/2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨4*(1/δ^19)/κ,by positivity,?_⟩
  intro n K hK hp i A hA
  have hf := B_unit hK i
  have h₀ := loss_nonneg hK.sub
  have ha : 0 ≤ ∫ x, B K i x*A x ∂Face.μ n := integral_nonneg (hf.mul hA).lo
  have hb := badCost_high hf (B_sign hK i) hA hk
  rw [B_complement hK] at hb
  apply bad_normalize ha h₀ hp (by positivity) hk hx
  refine (hb.trans (young_tenth h₀ ha hδ)).trans_eq ?_
  unfold δ
  ring

end Midpoint
