-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Transport

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

theorem weight_pos {t : ℝ} (ht : |t| < 1) : 0 < 1 - t^2 := by
  nlinarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]

/-- The beta(3,3) cumulative distribution, rescaled to [-1,1].
Its inverse is a contraction in the arctanh metric. -/
def squareMap : MarginalMap (fun t => (1-t^2)^2) 1 where
  S := fun t => (15/8) * (t - (2/3)*t^3 + (1/5)*t^5)
  c := 15/8
  hc := by norm_num
  hk := le_rfl
  cw := by fun_prop
  hw := by intro; exact sq_nonneg _
  hp := fun _ ht => pow_pos (weight_pos ht) _
  hd := by
    intro t
    have h := hasDerivAt_id' t
    convert! ((h.sub ((h.pow 3).const_mul (2/3))).add
      ((h.pow 5).const_mul (1/5))).const_mul (15/8) using 1
    simp only [Nat.cast_ofNat]
    ring
  left := by norm_num
  right := by norm_num
  bound := by
    intro t ht
    have hp := weight_pos ht
    have hh : 0 ≤ 56 + 33*t^2 - 9*t^4 := by
      nlinarith [mul_nonneg hp.le (sq_nonneg t)]
    apply sub_nonneg.mp
    convert! div_nonneg (mul_nonneg (pow_nonneg hp.le 3) hh) (show (0:ℝ) ≤ 64 by norm_num) using 1
    ring

/-- Tail divided by the density is no larger than for the uniform interval.
The inverse matching probabilities is therefore 2-Lipschitz in u. -/
theorem even_map {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t)
    (hp : ∀ t, |t| < 1 → 0 < w t) (he : ∀ t, w (-t) = w t)
    (hm : AntitoneOn w (Icc 0 1)) : Nonempty (MarginalMap w 2) := by
  let I := fun t => ∫ u in (0:ℝ)..t, w u
  let c := (I 1)⁻¹
  let S := fun t => c * I t
  have hi : 0 < I 1 := intervalIntegral.integral_pos zero_lt_one hw.continuousOn
    (fun t _ => hn t) ⟨0, left_mem_Icc.mpr zero_le_one, hp 0 (by norm_num)⟩
  have hc : 0 < c := inv_pos.mpr hi
  have h1 : S 1 = 1 := inv_mul_cancel₀ hi.ne'
  have hodd (t : ℝ) : S (-t) = -S t := by
    have hu := intervalIntegral.integral_comp_neg (f := w) (a := (0:ℝ)) (b := t)
    simp only [he,neg_zero] at hu
    unfold S I
    rw [hu, intervalIntegral.integral_symm, mul_neg]
  have hb (t : ℝ) (ht : t ∈ Icc 0 1) :
      1 - S t ^ 2 ≤ 2 * (c*w t) * (1-t^2) := by
    have hu : 1 - S t ≤ c * ((1-t)*w t) := by
      have hl := intervalIntegral.integral_mono_on (μ := volume) ht.2
        (hw.intervalIntegrable t 1) (intervalIntegrable_const (c := w t))
        (fun u hu => hm ht ⟨ht.1.trans hu.1,hu.2⟩ hu.1)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hl
      rw [← h1, show S 1 - S t = c * ∫ u in t..1, w u by
        unfold S I
        rw [← mul_sub,intervalIntegral.integral_interval_sub_left
          (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hl hc.le
    have hv : 0 ≤ t - t^2 := by nlinarith [ht.1,ht.2]
    nlinarith only [sq_nonneg (S t-1),hu,mul_nonneg (mul_nonneg hc.le (hn t)) hv]
  refine ⟨S,c,hc,by norm_num,hw,hn,hp,?_,by rw [hodd,h1],h1,?_⟩
  · intro t
    have hd : HasDerivAt I (w t) t := intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable _ _) hw.aestronglyMeasurable.stronglyMeasurableAtFilter
        hw.continuousAt
    exact hd.const_mul _
  · intro t ht
    rcases le_total 0 t with h|h
    · exact hb t ⟨h,(abs_lt.mp ht).2.le⟩
    · simpa only [hodd,he,neg_sq] using hb (-t) ⟨neg_nonneg.mpr h,by linarith [(abs_lt.mp ht).1]⟩

def clipWeight (t : ℝ) := (min 1 (1000 * (1-t^2)))^2

theorem clip_map : Nonempty (MarginalMap clipWeight 2) := by
  apply even_map
  · unfold clipWeight; fun_prop
  · intro t; exact sq_nonneg _
  · intro t ht
    exact pow_pos (lt_min zero_lt_one (mul_pos (by norm_num) (weight_pos ht))) 2
  · intro t; simp [clipWeight]
  · intro t ht u hu htu
    have hn : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
    exact pow_le_pow_left₀ (le_min zero_le_one (by positivity))
      (min_le_min le_rfl (by nlinarith [ht.1])) 2

end Face
end CubeLocal
