-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LinearFourth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K T : Set (Space n)} {i : Fin n}

structure FreeExtension (K T : Set (Space n)) (i : Fin n) : Prop where
  body : Body K
  sub : K ⊆ T
  cube : T ⊆ CubeLocal.cube n
  meas : MeasurableSet T
  free : ∀ x ∈ CubeLocal.cube n, ∀ t ∈ Icc (-1:ℝ) 1, (Function.update x i t ∈ T ↔ x ∈ T)

def ratioMass (K T : Set (Space n)) := (Face.μ n).real K / (Face.μ n).real T

theorem FreeExtension.mass (h : FreeExtension K T i) : 0 < (Face.μ n).real K := by
  rw [mass_loss h.body (h.sub.trans h.cube)]
  exact sub_pos.mpr (loss_lt_one h.body)

theorem FreeExtension.outer (h : FreeExtension K T i) : 0 < (Face.μ n).real T :=
  h.mass.trans_le (measureReal_mono h.sub)

theorem FreeExtension.range (h : FreeExtension K T i) : ratioMass K T ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos h.mass h.outer,(div_le_one h.outer).mpr (measureReal_mono h.sub)⟩

theorem FreeExtension.retention_out (h : FreeExtension K T i)
    {x : Space n} (hx : x ∈ CubeLocal.cube n) (ht : x ∉ T) : retention K i x = 0 := by
  have he : lineSet K i x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t hh
    exact ht ((h.free x hx t (lineSet_sub (h.sub.trans h.cube) i x hh)).mp (h.sub hh))
  rw [retention,he,measureReal_empty]

theorem FreeExtension.line_power (h : FreeExtension K T i) :
    (Face.μ n).real K * ratioMass K T ^ 2 ≤ lineCube K i := by
  let d := ratioMass K T
  have hd : 0 < d := h.range.1
  have hf := line_unit h.body.compact.measurableSet i
  have hi : Integrable (T.indicator (fun _ => 2*d^3)) (Face.μ n) :=
    (integrable_const _).indicator h.meas
  have he : (∫ x, 3*d^2*retention K i x - T.indicator (fun _ => 2*d^3) x ∂Face.μ n)
      ≤ lineCube K i := by
    apply integral_mono_ae ((hf.int.const_mul _).sub hi) (hf.natpow 3).int
    filter_upwards [Face.ae_cube n] with x hx
    change 3*d^2*retention K i x - T.indicator (fun _ => 2*d^3) x ≤ retention K i x^3
    by_cases ht : x ∈ T
    · rw [indicator_of_mem ht]
      linarith only [mul_nonneg (sq_nonneg (retention K i x-d))
        (show 0 ≤ retention K i x+2*d by linarith [hf.lo x])]
    rw [indicator_of_notMem ht,h.retention_out hx ht]
    simp
  rw [integral_sub (hf.int.const_mul _) hi,integral_const_mul,line_total h.body.compact.measurableSet,
    integral_indicator h.meas,setIntegral_const,smul_eq_mul] at he
  have hv : (Face.μ n).real T * d = (Face.μ n).real K := mul_div_cancel₀ _ h.outer.ne'
  refine le_trans ?_ he
  change (Face.μ n).real K * d^2 ≤ _
  rw [← hv]
  exact le_of_eq (by ring)

theorem FreeExtension.retention_sq (h : FreeExtension K T i) :
    (Face.μ n).real K * ratioMass K T ≤
      ∫ x, retention K i x ^ 2 ∂Face.μ n := by
  let d := ratioMass K T
  have hf := line_unit h.body.compact.measurableSet i
  have hi : Integrable (T.indicator (fun _ => d^2)) (Face.μ n) :=
    (integrable_const _).indicator h.meas
  have he : (∫ x, 2*d*retention K i x - T.indicator (fun _ => d^2) x ∂Face.μ n)
      ≤ ∫ x, retention K i x^2 ∂Face.μ n := by
    apply integral_mono_ae ((hf.int.const_mul _).sub hi) (hf.natpow 2).int
    filter_upwards [Face.ae_cube n] with x hx
    change 2*d*retention K i x - T.indicator (fun _ => d^2) x ≤ retention K i x^2
    by_cases ht : x ∈ T
    · rw [indicator_of_mem ht]
      linarith only [sq_nonneg (retention K i x-d)]
    rw [indicator_of_notMem ht,h.retention_out hx ht]
    simp
  rw [integral_sub (hf.int.const_mul _) hi,integral_const_mul,line_total h.body.compact.measurableSet,
    integral_indicator h.meas,setIntegral_const,smul_eq_mul] at he
  have hv : (Face.μ n).real T * d = (Face.μ n).real K := mul_div_cancel₀ _ h.outer.ne'
  refine le_trans ?_ he
  change (Face.μ n).real K * d ≤ _
  rw [← hv]
  exact le_of_eq (by ring)

theorem FreeExtension.mean_loss (h : FreeExtension K T i) :
    (∫ x, 1-retention K i x ∂uniform K) ≤ 1-ratioMass K T := by
  have hf := line_unit h.body.compact.measurableSet i
  have hd : 0 < 1-loss K := sub_pos.mpr (loss_lt_one h.body)
  have hq := h.sub.trans h.cube
  have he := average_line h.body.compact.measurableSet i hf.compl.meas hf.compl.int
    (fun x t => congrArg (fun u => 1-u) (retention_update K i x t))
  simp only [mul_sub,mul_one,← sq] at he
  rw [int_on_body h.body hq,integral_sub hf.int (hf.natpow 2).int,line_total h.body.compact.measurableSet] at he
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [he,← mass_loss h.body hq]
  linarith only [h.retention_sq]

end Midpoint
