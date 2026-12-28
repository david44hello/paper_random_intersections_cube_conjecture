-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CapTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem event_normalize (hK : Body K) (hq : K ⊆ cube n) {A : Set (Space n)}
    (hA : MeasurableSet A) :
    (Face.μ n).real (A ∩ K) = (1-loss K) * (uniform K).real A := by
  rw [← mass_loss hK hq,Measure.real,← Measure.restrict_apply hA,cube_restrict hK hq,
    smul_apply,smul_eq_mul,ENNReal.toReal_mul]
  rfl

theorem caps_mid (hK : Body K) (hq : K ⊆ cube n) (L : Space n →ₗ[ℝ] ℝ) (s t : ℝ) :
    (uniform K).real {x | s < L x} * (uniform K).real {x | t < L x} ≤
      ((uniform K).real {x | (s+t)/2 < L x}) ^ 2 := by
  have hm (v : ℝ) : MeasurableSet {x | v < L x} :=
    measurableSet_lt measurable_const L.continuous_of_finiteDimensional.measurable
  have hn := hK.compact.measurableSet
  have h := midpoint_mass ((hm s).inter hn) ((hm t).inter hn) ((hm ((s+t)/2)).inter hn)
    (by
      rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
      refine ⟨?_,hK.convex hx' hy' (by norm_num) (by norm_num) (by norm_num)⟩
      change (s+t)/2 < L _
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      change s < L x at hx
      change t < L y at hy
      linarith)
  rw [event_normalize hK hq (hm s),event_normalize hK hq (hm t),event_normalize hK hq (hm _),
    mul_mul_mul_comm,mul_pow,← sq] at h
  exact (mul_le_mul_iff_right₀ (pow_pos (sub_pos.mpr (loss_lt_one hK)) 2)).mp h

theorem caps_symm (hK : Body K) (hq : K ⊆ cube n) (L : Space n →ₗ[ℝ] ℝ) (t : ℝ) :
    (uniform K).real {x | L x < -t} = (uniform K).real {x | t < L x} := by
  have hm := L.continuous_of_finiteDimensional.measurable
  have he : {x | L x < -t} ∩ K = Neg.neg ⁻¹' ({x | t < L x} ∩ K) := by
    ext x
    simp only [mem_preimage,mem_inter_iff,mem_ofPred_eq,map_neg,RadialGap.neg_mem_body hK]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,h₂⟩
  apply mul_left_cancel₀ (sub_pos.mpr (loss_lt_one hK)).ne'
  rw [← event_normalize hK hq (measurableSet_lt hm measurable_const),
    ← event_normalize hK hq (measurableSet_lt measurable_const hm),he]
  exact preimage_real (cube_reflect n)
    ((measurableSet_lt measurable_const hm).inter hK.compact.measurableSet)

theorem linear_fourth_unit (hK : Body K) (hq : K ⊆ cube n) (L : Space n →ₗ[ℝ] ℝ)
    (h₂ : (∫ x, L x ^ 2 ∂uniform K) = 1) :
    (∫ x, L x ^ 4 ∂uniform K) ≤ 10000000000 := by
  have := uniform_prob hK
  have hc := L.continuous_of_finiteDimensional
  refine cap_fourth _ hc.measurable ?_ h₂ (caps_mid hK hq L) (caps_symm hK hq L)
  obtain ⟨B,hB⟩ := hK.compact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B,?_⟩
  filter_upwards [uniform_interior hK] with x hx
  exact hB x (interior_subset hx)

end Midpoint
