-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BranchControl
public import Midpoint.PairEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

theorem seg_const_val (c : ℝ) : SegValue (fun _ => c) c :=
  ⟨integrable_const _, by simp⟩

theorem BddOne.scaled {f : ℝ → ℝ} (hf : BddOne f) (c : ℝ) :
    SegValue (fun x => c * f x) (c * ∫ x, f x ∂seg) :=
  ⟨hf.int.const_mul _,integral_const_mul _ _⟩

variable {f g : ℝ → ℝ} {m b c : ℝ}

theorem avg_five (hm : 0 ≤ m) (hf : EvenControl f b) :
    (∫ x, (m + f x)^5 ∂seg) ≤ Real.sqrt (m^2+b^2)^5 := by
  have h := hf.toBddOne
  have he := seg_const_val (m^5)
    |>.add (h.scaled (5*m^4))
    |>.add ((h.pow 2).scaled (10*m^3))
    |>.add ((h.pow 3).scaled (10*m^2))
    |>.add ((h.pow 4).scaled (5*m))
    |>.add ((h.pow 5).scaled 1)
  have he' := he.2
  simp only [hf.centered] at he'
  have ha (x) : (m + f x)^5 = m^5 + 5*m^4*f x + 10*m^3*f x^2 +
      10*m^2*f x^3 + 5*m*f x^4 + 1*f x^5 := by ring
  simp_rw [ha]
  rw [he']
  refine le_trans ?_ (even_five hm hf.pos)
  linarith only [mul_le_mul_of_nonneg_left hf.gap (show 0 ≤ m^3 by positivity),
    mul_le_mul_of_nonneg_left hf.three (sq_nonneg m),mul_le_mul_of_nonneg_left hf.four hm,hf.five]

theorem avg_three (hm : 0 ≤ m) (hf : EvenControl f b) (hg : OddControl g c) :
    (∫ x, ((m + f x + g x)^3 + (m + f x - g x)^3)/2 ∂seg) ≤
      Real.sqrt (m^2+b^2+c^2)^3 := by
  have h := hf.toBddOne
  have k := hg.toBddOne
  have he := seg_const_val (m^3)
    |>.add (h.scaled (3*m^2))
    |>.add ((h.pow 2).scaled (3*m))
    |>.add ((h.pow 3).scaled 1)
    |>.add ((k.pow 2).scaled (3*m))
    |>.add ((h.mul (k.pow 2)).scaled 3)
  have he' := he.2
  simp only [hf.centered] at he'
  have ha (x) : ((m + f x + g x)^3 + (m + f x - g x)^3)/2 =
      m^3 + 3*m^2*f x + 3*m*f x^2 + 1*f x^3 + 3*m*g x^2 + 3*(f x*g x^2) := by ring
  simp_rw [ha]
  rw [he']
  refine le_trans ?_ (mixed_three hm hf.pos hg.pos)
  linarith only [mul_le_mul_of_nonneg_left hf.gap hm,mul_le_mul_of_nonneg_left hg.gap hm,
    hf.three,mixed_moment hf hg]

theorem adjoint_split (hg : UnitTest g) (k : ℕ) :
    (∫ x, adjointAvg g x ^ k ∂Face.marginal) =
    ∫ x, ((pairMass g + centeredPart g x + oddPart g x)^k +
      (pairMass g + centeredPart g x - oddPart g x)^k)/2 ∂seg := by
  have hh := adjoint_unit hg
  have hh' : UnitTest (fun x => adjointAvg g x ^ k) :=
    ⟨hh.meas.pow_const _,fun _ => pow_nonneg (hh.lo _) _,
      fun _ => pow_le_one₀ (hh.lo _) (hh.hi _)⟩
  rw [marginal_split hh']
  apply integral_congr_ae
  filter_upwards with x
  have h₁ : pairMass g + centeredPart g x + oddPart g x = adjointAvg g x := by
    unfold centeredPart evenPart oddPart
    ring
  have h₂ : pairMass g + centeredPart g x - oddPart g x = adjointAvg g (-x) := by
    unfold centeredPart evenPart oddPart
    ring
  rw [h₁,h₂]

theorem dual_three : DualNorm 3 False := by
  intro g hg _
  rw [adjoint_split hg]
  refine (avg_three (pairMass_bounds hg).1 (even_control hg) (odd_control hg)).trans ?_
  rw [Real.sq_sqrt (energySeg_nonneg _),Real.sq_sqrt (energySeg_nonneg _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (pair_energy hg)) _

theorem dual_five : DualNorm 5 True := by
  intro g hg he
  rw [adjoint_split hg]
  simp_rw [odd_vanish hg (he trivial),add_zero, sub_zero, add_self_div_two]
  refine (avg_five (pairMass_bounds hg).1 (even_control hg)).trans ?_
  rw [Real.sq_sqrt (energySeg_nonneg _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt ((le_add_of_nonneg_right (energySeg_nonneg _)).trans (pair_energy hg))) _

theorem midpoint_norm : midpointNorm := norm_of_dual dual_three dual_five

theorem expansion : Expansion := expansion_from_norm midpoint_norm

theorem polynomial_range : PolynomialRange := polynomial_from_norm midpoint_norm

end Midpoint
