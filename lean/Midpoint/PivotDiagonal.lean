-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Prediction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open Matrix
variable {n : ℕ} {K T : Set (Space n)} {i : Fin n}

theorem FreeExtension.full_line (h : FreeExtension K T i) :
    (∫ x in T, 3*x i^2 ∂Face.μ n) = (Face.μ n).real T := by
  let f : Density n := fun x => 3*x i^2
  have hf : Continuous f := by unfold f; fun_prop
  have hm := hf.measurable.indicator h.meas
  have hi := (Face.int hf).indicator h.meas
  change (∫ x in T, f x ∂Face.μ n) = _
  rw [← integral_indicator h.meas,Face.μ,← refresh_integral i hm hi,← integral_indicator_one h.meas]
  apply integral_congr_ae
  filter_upwards [Face.ae_cube n] with x hx
  have he : (fun t => T.indicator f (Function.update x i t)) =ᵐ[Face.marginal]
      fun t => T.indicator (1 : Density n) x * (3*t^2) := by
    filter_upwards [marginal_ae] with t ht
    by_cases h₀ : x ∈ T
    · rw [indicator_of_mem ((h.free x hx t ht).mpr h₀),indicator_of_mem h₀]
      simp [f]
    rw [indicator_of_notMem (mt (h.free x hx t ht).mp h₀),indicator_of_notMem h₀,zero_mul]
  have ht := (origin_line (b := 1) ⟨zero_le_one,le_rfl⟩).2
  rw [Measure.restrict_eq_self_of_ae_mem marginal_ae] at ht
  rw [integral_congr_ae he,integral_const_mul,integral_const_mul]
  simp only [← sq] at ht
  rw [ht]
  ring

theorem event_diag (A : Set (Space n)) (i : Fin n) :
    eventMatrix A i i =
      (∫ x in A, 3*x i^2 ∂Face.μ n) / (Face.μ n).real A := by
  rw [eventMatrix,Matrix.of_apply,integral_const_mul]
  simp_rw [sq]
  ring

theorem FreeExtension.diagonal_le (h : FreeExtension K T i) :
    eventMatrix K i i ≤ 3 ∧ eventMatrix K i i - 1 ≤ 5*(1-ratioMass K T) := by
  have hi : Integrable (fun x : Space n => 3*x i^2) (Face.μ n) := Face.int (by fun_prop)
  have h₁ : (∫ x in K, 3*x i^2 ∂Face.μ n) ≤ 3 * (Face.μ n).real K := by
    have h₀ : (∫ x in K, 3*x i^2 ∂Face.μ n) ≤ ∫ _ in K, (3:ℝ) ∂Face.μ n := by
      apply integral_mono_ae hi.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_of_ae (Face.ae_cube n)] with x hx
      linarith [((sq_le_one_iff_abs_le_one _).mpr (cube_mem.mp hx i))]
    rw [setIntegral_const,smul_eq_mul,mul_comm] at h₀
    exact h₀
  have h₂ : (∫ x in K, 3*x i^2 ∂Face.μ n) ≤ (Face.μ n).real T := by
    rw [← h.full_line]
    exact setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => by positivity)
      (ae_of_all _ fun _ hx => h.sub hx)
  have hc : eventMatrix K i i ≤ 3 := by rw [event_diag,div_le_iff₀ h.mass]; exact h₁
  have hd := h.range
  refine ⟨hc,?_⟩
  have he : eventMatrix K i i * ratioMass K T ≤ 1 := by
    rw [event_diag,ratioMass,div_mul_div_cancel₀ h.mass.ne',div_le_one h.outer]
    exact h₂
  linarith only [he,mul_le_mul_of_nonneg_right (show eventMatrix K i i ≤ 3 from hc)
    (sub_nonneg.mpr hd.2),hd.2]

theorem event_uniform (hK : Body K) (hq : K ⊆ cube n) (v : Space n) :
    v ⬝ᵥ (eventMatrix K *ᵥ v) = 3 * ∫ x, (v ⬝ᵥ x)^2 ∂uniform K := by
  have hd := sub_pos.mpr (loss_lt_one hK)
  rw [event_quadratic, int_on_body hK hq, mass_loss hK hq]
  field_simp

theorem FreeExtension.row_min (h : FreeExtension K T i) {v : Space n} (hv : v i = 1) :
    ratioMass K T ^ 2 ≤ v ⬝ᵥ (eventMatrix K *ᵥ v) := by
  rw [event_quadratic]
  have hm := h.mass
  have ht := h.line_power.trans (lineCube_le h.body.compact.measurableSet hv)
  field_simp
  linarith only [ht]

theorem FreeExtension.diagonal_min (h : FreeExtension K T i) :
    ratioMass K T ^ 2 ≤ eventMatrix K i i := by
  have hv := h.row_min (v := Pi.single i 1) (by simp)
  simpa [dotProduct_single,single_dotProduct,mulVec_single] using hv

theorem FreeExtension.row_prediction (h : FreeExtension K T i) {v : Space n} (hv : v i = 1) :
    eventMatrix K i i - v ⬝ᵥ (eventMatrix K *ᵥ v) ≤
      12000000*(1-ratioMass K T)^(3/2:ℝ) := by
  let Y : Space n →ₗ[ℝ] ℝ := {
    toFun := fun x => v ⬝ᵥ x - x i
    map_add' := by intro x y; rw [dotProduct_add, Pi.add_apply]; ring
    map_smul' := by intro a x; rw [dotProduct_smul, Pi.smul_apply,smul_sub]; rfl }
  have he (x t) : Y (Function.update x i t) = Y x := by
    have hx : Function.update x i t = x + Pi.single i (t - x i) := by
      ext j; by_cases hj : j=i <;> simp [hj]
    change v ⬝ᵥ (Function.update x i t) - Function.update x i t i = v ⬝ᵥ x - x i
    rw [Function.update_self,hx,dotProduct_add,dotProduct_single,hv]
    ring
  have ht := h.predict Y he
  have hq := h.sub.trans h.cube
  have hx (x : Space n) : x i + Y x = v ⬝ᵥ x := by
    change x i + (v ⬝ᵥ x - x i) = _
    ring
  simp_rw [hx] at ht
  rw [event_uniform h.body hq,event_diag,int_on_body h.body hq,mass_loss h.body hq,
    mul_div_cancel_left₀ _ (sub_pos.mpr (loss_lt_one h.body)).ne',integral_const_mul]
  exact ht

theorem FreeExtension.pivotLog_bound (h : FreeExtension K T i) {v : Space n} (hv : v i = 1) :
    ratioMass K T * (eventMatrix K i i - 1 - Real.log (v ⬝ᵥ (eventMatrix K *ᵥ v))) ≤
      12000200 * (1-ratioMass K T)^(3/2:ℝ) := by
  let r := v ⬝ᵥ (eventMatrix K *ᵥ v)
  let c := eventMatrix K i i
  have hy : 0 < ratioMass K T := h.range.1
  have hl : ratioMass K T^2 ≤ min r c := le_min (h.row_min hv) h.diagonal_min
  have hm : 0 < min r c := (pow_pos hy 2).trans_le hl
  have hg : c-min r c ≤ 12000000*(1-ratioMass K T)^(3/2:ℝ) := by
    rcases le_total r c with hx|hx
    · rw [min_eq_left hx]
      exact h.row_prediction hv
    rw [min_eq_right hx,sub_self]
    have ht := sub_nonneg.mpr h.range.2
    positivity
  have ht := sparse_log_pivot hy h.range.2 h.diagonal_le.1 hl (min_le_right _ _)
    h.diagonal_le.2 (by norm_num) hg
  have he := Real.log_le_log hm (min_le_left _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) hy.le) ?_
  convert ht using 1
  norm_num

theorem delta_free (hK : Body K) (hq : K ⊆ cube n) {U : Fin n → Set (Space n)}
    (hU : ∀ i, FreeExtension K (U i) i) :
    let p := (Face.μ n).real K
    p * deltaMatrix (eventMatrix K) ≤
      12000200 * ∑ i, (Face.μ n).real (U i) * (1-ratioMass K (U i))^(3/2:ℝ) := by
  intro p
  have hp : 0 < p := by
    unfold p; rw [mass_loss hK hq]; exact sub_pos.mpr (loss_lt_one hK)
  obtain ⟨A,_,hA,w,hw,he,hd⟩ := unit_ldl _ (event_pos hp)
  have hd' : deltaMatrix (eventMatrix K) =
      ∑ i, (eventMatrix K i i - 1 - Real.log (w i)) := by
    rw [deltaMatrix,hd,Real.log_prod (fun i _ => (hw i).ne'),
      Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rfl
  rw [hd',Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : A i ⬝ᵥ (eventMatrix K *ᵥ A i) = w i := by
    have hh := congrArg (fun M : Mat n => M i i) he
    rw [dotProduct_mulVec]
    simpa [Matrix.mul_apply,dotProduct,vecMul] using hh
  have hb := (hU i).pivotLog_bound (v := A i) (hA i)
  have hx := mul_le_mul_of_nonneg_left hb (hU i).outer.le
  have hm : (Face.μ n).real (U i)*ratioMass K (U i) = p :=
    mul_div_cancel₀ _ (hU i).outer.ne'
  rw [h,← mul_assoc,hm] at hx
  exact hx.trans_eq (by ring)

end Midpoint
