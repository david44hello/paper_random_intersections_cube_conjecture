-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LogEnvelope
public import Midpoint.EvenFive
public import Midpoint.MixedThree
public import Midpoint.OddPoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

structure BddOne (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ 1

structure EvenControl (f : ℝ → ℝ) (b : ℝ) : Prop extends BddOne f where
  pos : 0 ≤ b
  centered : (∫ x, f x ∂seg) = 0
  gap : (∫ x, f x^2 ∂seg) ≤ b^2/6
  eval : ∀ᵐ x ∂seg, f x^2 ≤ evenBound x * b^2

structure OddControl (g : ℝ → ℝ) (c : ℝ) : Prop extends BddOne g where
  pos : 0 ≤ c
  gap : (∫ x, g x^2 ∂seg) ≤ c^2/2
  eval : ∀ᵐ x ∂seg, g x^2 ≤ oddBound x * c^2

variable {f g : ℝ → ℝ} {b c : ℝ}

theorem BddOne.int (hf : BddOne f) : Integrable f seg := bound_int hf.meas hf.bound

theorem BddOne.pow (hf : BddOne f) (n : ℕ) : BddOne (fun x => f x^n) := by
  refine ⟨hf.meas.pow_const _,fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hf.bound x)

theorem BddOne.mul (hf : BddOne f) (hg : BddOne g) : BddOne (fun x => f x * g x) := by
  refine ⟨hf.meas.mul hg.meas,fun x => ?_⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound x)).trans (hg.bound x)

theorem EvenControl.four (hf : EvenControl f b) :
    (∫ x, f x^4 ∂seg) ≤ 183/1000 * b^4 := by
  have hi := evenBound_sq.1
  have h₁ : (∫ x, f x^4 ∂seg) ≤
      ∫ x, (evenBound x^2 - 3/20*evenBound x)*b^4 + (3/20*b^2)*f x^2 ∂seg := by
    apply integral_mono_ae (hf.toBddOne.pow 4).int
      ((hi.mul_const _).add ((hf.toBddOne.pow 2).int.const_mul _))
    filter_upwards [hf.eval,seg_ae_open] with x he hx
    have hl : 3/20 ≤ evenBound x := (log_ceiling hx.1.le hx.2).1
    have hp := mul_le_mul_of_nonneg_right hl (sq_nonneg b)
    change f x ^ 4 ≤ (evenBound x^2 - 3/20*evenBound x)*b^4 + (3/20*b^2)*f x^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr he)
      (add_nonneg (sub_nonneg.mpr hp) (sq_nonneg (f x)))]
  rw [integral_add (hi.mul_const _) ((hf.toBddOne.pow 2).int.const_mul _),
    integral_mul_const,integral_const_mul] at h₁
  nlinarith only [h₁, mul_le_mul_of_nonneg_right evenBound_sq.2 (show 0 ≤ b^4 by positivity),
    mul_le_mul_of_nonneg_left hf.gap (sq_nonneg b)]

theorem EvenControl.six (hf : EvenControl f b) :
    (∫ x, f x^6 ∂seg) ≤ 1/4 * b^6 := by
  refine le_trans (integral_mono_ae (hf.toBddOne.pow 6).int
    (evenBound_cube.1.mul_const (b^6)) ?_) ?_
  · filter_upwards [hf.eval] with x he
    have h := pow_le_pow_left₀ (sq_nonneg _) he 3
    rw [mul_pow,← pow_mul,← pow_mul] at h
    exact h
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right evenBound_cube.2 (by positivity)

theorem OddControl.four (hg : OddControl g c) :
    (∫ x, g x^4 ∂seg) ≤ 973/1000 * c^4 := by
  refine le_trans (integral_mono_ae (hg.toBddOne.pow 4).int
    (oddBound_sq.1.mul_const (c^4)) ?_) ?_
  · filter_upwards [hg.eval] with x he
    have h := pow_le_pow_left₀ (sq_nonneg _) he 2
    rw [mul_pow,← pow_mul,← pow_mul] at h
    exact h
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right oddBound_sq.2 (by positivity)

theorem EvenControl.three (hf : EvenControl f b) :
    (∫ x, f x^3 ∂seg) ≤ 7/40 * b^3 := by
  have h := hf.toBddOne
  have hs := seg_cs (f := f) (g := fun x => f x^2) (h.pow 2).int
    ((h.pow 2).pow 2).int (h.mul (h.pow 2)).int
  simp_rw [show ∀ t : ℝ, t * t^2 = t^3 by intro; ring,
    show ∀ t : ℝ, (t^2)^2 = t^4 by intro; ring] at hs
  have he := hs.trans (mul_le_mul hf.gap hf.four
    (integral_nonneg fun _ => by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by have := hf.pos; positivity)
  exact he.trans (by ring_nf; nlinarith [show 0 ≤ b^6 by positivity])

theorem EvenControl.five (hf : EvenControl f b) :
    (∫ x, f x^5 ∂seg) ≤ 22/100 * b^5 := by
  have h := hf.toBddOne
  have hs := seg_cs (f := fun x => f x^2) (g := fun x => f x^3) ((h.pow 2).pow 2).int
    ((h.pow 3).pow 2).int ((h.pow 2).mul (h.pow 3)).int
  simp_rw [show ∀ t : ℝ, t^2 * t^3 = t^5 by intro; ring,
    show ∀ t : ℝ, (t^2)^2 = t^4 by intro; ring,
    show ∀ t : ℝ, (t^3)^2 = t^6 by intro; ring] at hs
  have he := hs.trans (mul_le_mul hf.four hf.six
    (integral_nonneg fun _ => by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by have := hf.pos; positivity)
  exact he.trans (by ring_nf; nlinarith [show 0 ≤ b^10 by positivity])

theorem mixed_moment (hf : EvenControl f b) (hg : OddControl g c) :
    3 * (∫ x, f x * g x^2 ∂seg) ≤ 121/100 * b * c^2 := by
  have h := hf.toBddOne
  have k := hg.toBddOne.pow 2
  have hs := seg_cs (f := f) (g := fun x => g x^2) (h.pow 2).int (k.pow 2).int (h.mul k).int
  simp_rw [show ∀ t : ℝ, (t^2)^2 = t^4 by intro; ring] at hs
  have he := hs.trans (mul_le_mul hf.gap hg.four
    (integral_nonneg fun _ => by positivity) (by positivity))
  apply le_of_sq_le_sq _ (by have := hf.pos; positivity)
  nlinarith only [he, show 0 ≤ b^2*c^4 by positivity]

end Midpoint
