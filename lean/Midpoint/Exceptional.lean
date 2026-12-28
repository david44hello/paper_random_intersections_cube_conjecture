-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DualMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {f g : Density n}

theorem even_pair_norm (n : ℕ) : PairNorm n (5/4) True :=
  pair_tensor (by norm_num) (scalar_of_dual (by decide)
    ⟨by norm_num,by norm_num,by norm_num⟩ dual_five) n

theorem mixed_pair_norm (hf : UnitTest f) (hg : UnitTest g) (hs : SignTest g) :
    (∫ z, f z.1 * g (mid z) ∂onPair n) ≤
    (∫ x, f x ∂Face.μ n)^(4/5:ℝ) * Real.sqrt (∫ s, g s ^ 2 ∂centers n) := by
  have h := even_pair_norm n _ _ hf hg (fun _ => hs)
  have h₁ : (∫ z, f z.1 ^ (5/4:ℝ) ∂onPair n) = ∫ x, f x ^ (5/4:ℝ) ∂Face.μ n :=
    transfer measurePreserving_fst (hf.meas.pow_const _)
  rw [pair_mid_square hg,h₁,show ((5/4:ℝ)⁻¹) = 4/5 by norm_num,← one_div (2:ℝ),
    ← Real.sqrt_eq_rpow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _) _ (by norm_num)
  apply integral_mono (hf.rpow (by norm_num : (0:ℝ) ≤ 5/4)).int hf.int
  intro x
  exact Real.rpow_le_self_of_le_one (hf.lo x) (hf.hi x) (by norm_num)

theorem norm_average (hf : UnitTest f) (hs : SignTest f) :
    Real.sqrt (∫ s, midpointAverage f s ^ 2 ∂centers n) ≤
    (∫ x, f x ∂Face.μ n)^(4/5:ℝ) := by
  have hg := unit_average hf
  have h := mixed_pair_norm hf hg (average_sign_test hf.meas hs)
  rw [pair_mid_avg hf hg] at h
  simp_rw [← sq] at h
  let a := ∫ s, midpointAverage f s ^ 2 ∂centers n
  have ha : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  rcases ha.eq_or_lt with he|he
  · change Real.sqrt a ≤ _
    rw [← he,Real.sqrt_zero]
    exact Real.rpow_nonneg (integral_nonneg hf.lo) _
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 he)).mp
  rw [← sq, Real.sq_sqrt ha]
  exact h

theorem B_sign (hK : Inside K) (i : Fin n) : SignTest (B K i) := by
  intro x y h
  have he : lineSet K i y = lineSet K i x := by
    ext t
    have ha (j : Fin n) : |Function.update y i t j| = |Function.update x i t j| := by
      by_cases e : j = i <;> simp [e,h]
    exact ⟨fun hy => hK.signs _ hy _ fun j => (ha j).symm,fun hx => hK.signs _ hx _ ha⟩
  change volume.real (lineSet K i y) / 2 = volume.real (lineSet K i x) / 2
  rw [he]

theorem B_unit (hK : Inside K) (i : Fin n) : UnitTest (B K i) :=
  ⟨B_meas hK.body i,fun x => (hK.range i x).1,fun x => (hK.range i x).2⟩

def badMidpoints (B : Density n) (κ : ℝ) : Set (Space n) :=
  {s | κ < midpointAverage (fun z => 1-B z) s}

def badCost (B A : Density n) (κ : ℝ) :=
  ∫ z in mid ⁻¹' badMidpoints B κ, (B z.1*A z.1) * B z.2 ∂onPair n

theorem unit_complement (hf : UnitTest f) : UnitTest (fun x => 1-f x) :=
  ⟨measurable_const.sub hf.meas,fun x => sub_nonneg.mpr (hf.hi x),fun x => sub_le_self _ (hf.lo x)⟩

theorem badCost_pair (hf : UnitTest f) (hg : UnitTest g) {κ : ℝ} (hk : 0 < κ) :
    κ * badCost f g κ ≤ ∫ z, (f z.1*g z.1)*midpointAverage (fun x => 1-f x) (mid z) ∂onPair n := by
  have hq := unit_average (unit_complement hf)
  have ha := hf.mul hg
  have hm : MeasurableSet (mid ⁻¹' badMidpoints f κ) :=
    mid_continuous.measurable (measurableSet_lt measurable_const hq.meas)
  have hi := (ha.comp (measurable_fst (β := Space n))).mul (hf.comp measurable_snd)
  have hj := (ha.comp measurable_fst).mul (hq.comp mid_continuous.measurable)
  rw [badCost,← integral_indicator hm,← integral_const_mul]
  apply integral_mono ((hi.int.indicator hm).const_mul κ) hj.int
  intro z
  dsimp only
  by_cases hz : z ∈ mid ⁻¹' badMidpoints f κ
  · rw [indicator_of_mem hz]
    have hb' : κ ≤ midpointAverage (fun x => 1-f x) (mid z) := le_of_lt hz
    change κ * (f z.1*g z.1*f z.2) ≤ _
    rw [mul_comm κ, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hk.le (hf.hi z.2)).trans hb') (ha.lo z.1)
  rw [indicator_of_notMem hz,mul_zero]
  exact hj.lo z

theorem badCost_le (hf : UnitTest f) (hs : SignTest f) (hg : UnitTest g) {κ : ℝ} (hk : 0 < κ) :
    κ * badCost f g κ ≤
      (∫ x, f x*g x ∂Face.μ n)^(4/5:ℝ) * (∫ x, 1-f x ∂Face.μ n)^(4/5:ℝ) := by
  have ht := unit_complement hf
  have hu : SignTest (fun x => 1-f x) := fun x y h => by dsimp; rw [hs x y h]
  have hq := unit_average ht
  have ha := hf.mul hg
  have hb := mixed_pair_norm ha hq (average_sign_test ht.meas hu)
  refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left (norm_average ht hu)
    (Real.rpow_nonneg (integral_nonneg ha.lo) _)))
  exact badCost_pair hf hg hk

theorem young_four {p a δ : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hδ : 0 < δ) :
    a^(4/5:ℝ) * p^(4/5:ℝ) ≤ δ*a + (p/δ)^4 := by
  have hy := Real.young_inequality_of_nonneg
    (show 0 ≤ (δ*a)^(4/5:ℝ) by positivity) (show 0 ≤ (p/δ)^(4/5:ℝ) by positivity)
    (show Real.HolderConjugate (5/4) 5 from ⟨by norm_num,by norm_num,by norm_num⟩)
  rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    show (4/5:ℝ)*(5/4) = 1 by norm_num,Real.rpow_one,
    show (4/5:ℝ)*5 = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← Real.mul_rpow (by positivity) (by positivity),
    show δ*a*(p/δ)=a*p by field_simp,Real.mul_rpow ha hp] at hy
  linarith [show 0 ≤ (p/δ)^4 by positivity,mul_nonneg hδ.le ha]

/-- The sampled base law has density B/d on each factor. The unused coordinate
is an independent dummy variable. The estimate is uniform in the section and test. -/
def BadEstimate (j : ℕ) : Prop :=
  ∀ κ ξ : ℝ, 0 < κ → 0 < ξ → ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ∀ K : Set (Space n), Inside K → loss K ≤ 1/2 →
    ∀ i : Fin n, ∀ A : Density n, UnitTest A →
    badCost (B K i) A κ / (1-loss K)^2 ≤
      ξ * ((∫ x, B K i x * A x ∂Face.μ n)/(1-loss K)) + C * loss K^j

theorem bad_normalize {j : ℕ} {a p b C κ ξ : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hc : 0 ≤ C) (hk : 0 < κ) (hx : 0 < ξ)
    (hb : κ*b ≤ κ*ξ/2 * a + C*p^j) :
    b/(1-p)^2 ≤ ξ*(a/(1-p)) + (4*C/κ)*p^j := by
  have hd : 0 < 1-p := by linarith
  have hd' : 1/4 ≤ (1-p)^2 := by nlinarith [sq_nonneg (p-1/2)]
  apply (mul_le_mul_iff_right₀ hk).mp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine hb.trans ?_
  have he : κ * (ξ * (a / (1-p)) + 4*C/κ * p^j) * (1-p)^2 =
      κ*ξ*a*(1-p) + 4*C*p^j*(1-p)^2 := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-p by linarith)
    (show 0 ≤ κ*ξ*a by positivity),mul_le_mul_of_nonneg_left hd' (show 0 ≤ C*p^j by positivity)]

theorem B_complement (hK : Inside K) (i : Fin n) :
    (∫ x, 1-B K i x ∂Face.μ n) = loss K := by
  rw [integral_sub (integrable_const _) (B_unit hK i).int,integral_const,
    probReal_univ,one_smul,B_mean hK,sub_sub_cancel]

theorem bad_four : BadEstimate 4 := by
  intro κ ξ hk hx
  let δ := κ*ξ/2
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨4*(1/δ^4)/κ,by positivity,?_⟩
  intro n K hK hp i A hA
  have hf := B_unit hK i
  have h₀ := loss_nonneg hK.sub
  have ha : 0 ≤ ∫ x, B K i x*A x ∂Face.μ n := integral_nonneg (hf.mul hA).lo
  have hb := badCost_le hf (B_sign hK i) hA hk
  rw [B_complement hK] at hb
  apply bad_normalize ha h₀ hp (by positivity) hk hx
  refine (hb.trans (young_four h₀ ha hδ)).trans_eq ?_
  rw [div_pow]
  unfold δ
  ring

end Midpoint
