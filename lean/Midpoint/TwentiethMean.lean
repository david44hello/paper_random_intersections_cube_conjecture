-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.RowNorm

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def peak : ℝ := 17/40

theorem scaled_twentieth {m v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) :
    ((m+peak*v)^20 - m^20 - 20*m^19*(peak*v)) / (36*peak^2) + m^20 ≤
      (m^2+v^2)^10 := by
  have ha : 0 < peak := by unfold peak; norm_num
  rcases hm.eq_or_lt with he|he
  · rw [← he]
    simp only [zero_add,zero_pow (by decide : (20:ℕ) ≠ 0),zero_pow (by decide : (19:ℕ) ≠ 0),
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,sub_zero,add_zero,mul_pow]
    rw [div_le_iff₀ (by positivity),← pow_mul]
    norm_num [peak]
    nlinarith only [show 0 ≤ v^20 by positivity]
  have h := twentieth_power (v/m) (div_nonneg hv he.le)
  change 1 + ((1+peak*(v/m))^20-1-20*peak*(v/m))/(36*peak^2) ≤ (1+(v/m)^2)^10 at h
  have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ m^20 by positivity)
  rw [show 1 + peak * (v/m) = (m+peak*v)/m by field_simp,
    show 1 + (v/m)^2 = (m^2+v^2)/m^2 by field_simp,
    div_pow,div_pow,← pow_mul,show (2:ℕ)*10=20 by decide] at h₁
  field_simp at h₁ ⊢
  linarith only [h₁]

theorem twentieth_line {m v t : ℝ} (hm : 0 ≤ m) (hv : 0 < v) (ht : |t| ≤ peak*v) :
    (m+t)^20 - m^20 - 20*m^19*t ≤
    (((m+peak*v)^20 - m^20 - 20*m^19*(peak*v))/(peak*v)^2)*t^2 := by
  have ha : 0 < peak := by unfold peak; norm_num
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact binomial_bound hm (by positivity) ht

theorem UnitTest.natpow {α : Type} [MeasurableSpace α] {f : α → ℝ} (hf : UnitTest f) (k : ℕ) :
    UnitTest (fun x => f x^k) :=
  ⟨hf.meas.pow_const _,fun t => pow_nonneg (hf.lo t) _,fun t => pow_le_one₀ (hf.lo t) (hf.hi t)⟩

theorem twentieth_avg {m v : ℝ} {g : ℝ → ℝ} (hg : UnitTest g) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (he : (∫ x, g x ∂seg) = m) (hs : (∫ x, (g x-m)^2 ∂seg) ≤ v^2/36)
    (hp : ∀ᵐ x ∂seg, |g x - m| ≤ peak*v) :
    (∫ x, g x ^ 20 ∂seg) ≤ (m^2+v^2)^10 := by
  have ha : 0 < peak := by unfold peak; norm_num
  rcases hv.eq_or_lt with hz|hv'
  · have ht : (fun x => g x ^ 20) =ᵐ[seg] fun _ => m^20 := by
      filter_upwards [hp] with x hx
      rw [← hz,mul_zero,abs_nonpos_iff,sub_eq_zero] at hx
      rw [hx]
    rw [integral_congr_ae ht,integral_const,probReal_univ,one_smul,← hz]
    norm_num [← pow_mul]
  let r := peak*v
  have hr : 0 < r := by unfold r; positivity
  let A := ((m+r)^20-m^20-20*m^19*r)/r^2
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg r)
    ring_nf
    positivity
  have hL : MemLp (fun x => g x-m) 2 seg := hg.L2.sub (memLp_const m)
  have hI := hL.integrable one_le_two
  have hq := (hg.natpow 20).int (μ := seg)
  have h₁ : (∫ x, g x^20 - m^20 - 20*m^19*(g x-m) ∂seg) ≤ ∫ x, A*(g x-m)^2 ∂seg := by
    apply integral_mono_ae ((hq.sub (integrable_const _)).sub (hI.const_mul _))
      (hL.integrable_sq.const_mul _)
    filter_upwards [hp] with x hx
    have hh := twentieth_line hm hv' hx
    rw [show m+(g x-m)=g x by ring] at hh
    exact hh
  rw [integral_sub (f := fun x => g x^20-m^20) ((hq.sub (integrable_const _))) (hI.const_mul _),
    integral_sub hq (integrable_const _),integral_const_mul,integral_sub hg.int (integrable_const _),
    he,integral_const,integral_const,probReal_univ,one_smul,one_smul,integral_const_mul] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hs hA)
  have h₃ : A*(v^2/36) = ((m+peak*v)^20 - m^20 - 20*m^19*(peak*v)) / (36*peak^2) := by
    unfold A r
    field_simp
  rw [h₃] at h₂
  exact le_trans (by linarith only [h₂]) (scaled_twentieth hm hv)

theorem twoStep_twentieth {f : ℝ → ℝ} (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    (∫ t, twoStep f t ^ 20 ∂Face.marginal) ≤ (∫ t, f t ^ 2 ∂Face.marginal)^10 := by
  rw [even_integrate ((twoStep_unit hf).natpow 20) (fun t => by simp [twoStep_even hf hs]),
    even_integrate (hf.natpow 2) (fun t => by simp [hs]),← segDeviation_identity hf]
  exact twentieth_avg (twoStep_unit hf) (integral_nonneg hf.lo) (Real.sqrt_nonneg _)
    (twoStep_mean hf hs) (twoStep_gap hf hs) (seg_ae_open.mono fun _ ht =>
      twoStep_sup hf hs ⟨ht.1.le,ht.2⟩)

end Midpoint
