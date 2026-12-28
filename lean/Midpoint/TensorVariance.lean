-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairSections

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K T : Set (Space n)}

def pairedCost (K T : Set (Space n)) (a b : ℝ) (i : Fin n) (p : Space n × Space n) :=
  a * lineCost K i (cubePair p).1 + b * lineCost T i (cubePair p).2

theorem pairedCost_int (hK : Inside K) (hT : Inside T) (a b : ℝ) (i : Fin n) :
    Integrable (pairedCost K T a b i) ((centers n).prod (Face.μ n)) ∧
    (∫ s, ∫ z, pairedCost K T a b i (s,z) ∂Face.μ n ∂centers n) =
      a * (∫ x, lineCost K i x ∂Face.μ n) + b * (∫ y, lineCost T i y ∂Face.μ n) := by
  have h₁ : MeasurePreserving (Prod.fst ∘ cubePair) ((centers n).prod (Face.μ n)) (Face.μ n) :=
    measurePreserving_fst.comp (cubePair_preserving n)
  have h₂ : MeasurePreserving (Prod.snd ∘ cubePair) ((centers n).prod (Face.μ n)) (Face.μ n) :=
    measurePreserving_snd.comp (cubePair_preserving n)
  have hi := (h₁.integrable_comp (cost_meas hK.body i).aestronglyMeasurable).2
    (cost_int hK.body hK.sub hK.signs i)
  have hj := (h₂.integrable_comp (cost_meas hT.body i).aestronglyMeasurable).2
    (cost_int hT.body hT.sub hT.signs i)
  have hint : Integrable (pairedCost K T a b i) ((centers n).prod (Face.μ n)) :=
    (hi.const_mul a).add (hj.const_mul b)
  refine ⟨hint,?_⟩
  rw [← integral_prod _ hint,← transfer h₁ (cost_meas hK.body i),
    ← transfer h₂ (cost_meas hT.body i),← integral_const_mul,← integral_const_mul]
  exact integral_add (hi.const_mul a) (hj.const_mul b)

theorem variance_accept (hK : Inside K) (hT : Inside T) (a b : ℝ)
    (h : ∀ (i : Fin n) (x y : Space n), x ∈ cube n → y ∈ cube n →
      variance triangular (pairProb (B K i x) (B T i y)) ≤
        a * lineCost K i x + b * lineCost T i y) :
    variance (centers n) (accept K T) ≤ a * M K + b * M T := by
  refine (variance_product (accept_meas hK.body hT.body) (accept_bound K T)).trans ?_
  rw [M_eq_cost hK.body hK.sub hK.signs,M_eq_cost hT.body hT.sub hT.signs,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hi,he⟩ := pairedCost_int hK hT a b i
  rw [← he]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
    hi.integral_prod_left
  filter_upwards [center_ae,hi.prod_right_ae] with s hs hs'
  let f := fun (t : ℝ) (z : Space n) =>
    pairProb (B K i (s+offset s z)) (B T i (s-offset s z)) t
  have hf : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    exact pair_measurable ((B_meas hK.body i).comp (by unfold offset; fun_prop))
      ((B_meas hT.body i).comp (by unfold offset; fun_prop)) measurable_fst
  have heq : (fun t => accept K T (Function.update s i t)) =ᵐ[triangular]
      fun t => ∫ z, f t z ∂Face.μ n :=
    triangular_ae.mono fun t ht => accept_update hK hT i s ht
  refine (variance_congr heq).le.trans ?_
  have hb : ∀ t z, |f t z| ≤ 1 :=
    fun _ _ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  refine (variance_mix triangular (Face.μ n) f hf hb).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _) hs'
  filter_upwards [Face.ae_cube n] with z hz
  obtain ⟨hx,hy⟩ := cube_endpoints hs hz
  exact h i _ _ hx hy

theorem variance_R₁ (hK : Inside K) : variance (midLaw (cube n)) (R₁ K) ≤ M K / 6 := by
  rw [midLaw_cube,variance_congr (R₁_accept K)]
  refine (variance_accept hK (cube_inside n) (1/6) 0 ?_).trans_eq (by ring)
  intro i x y _ hy
  have hb := hK.range i x
  rw [cube_B i hy,pair_variance hb.1 hb.2 le_rfl,lineCost,zero_mul]
  linarith [one_endpoint hb.1 hb.2]

theorem variance_R₂ (hK : Inside K) : variance (midLaw (cube n)) (R₂ K) ≤ 2 * M K / 3 := by
  rw [midLaw_cube,R₂_accept]
  refine (variance_accept hK hK (1/3) (1/3) ?_).trans_eq (by ring)
  intro i x y _ _
  unfold lineCost
  linarith [pair_variance_bound (hK.range i x) (hK.range i y)]

end Midpoint
