-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Dual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

namespace Band

/-- We taper the derivative at each end so that the derivative exists even
on level sets of positive measure. -/
def speed (h t : ℝ) := max 0 (min 1 (min (40*t/h) (40*(h-t)/h)))
def ramp (h t : ℝ) := ∫ r in (0:ℝ)..t, speed h r

variable {h : ℝ}

@[fun_prop] theorem cspeed (h : ℝ) : Continuous (speed h) := by unfold speed; fun_prop
theorem dramp (h t : ℝ) : HasDerivAt (ramp h) (speed h t) t :=
  intervalIntegral.integral_hasDerivAt_right ((cspeed h).intervalIntegrable _ _)
    (cspeed h).aestronglyMeasurable.stronglyMeasurableAtFilter (cspeed h).continuousAt
@[fun_prop] theorem cramp (h : ℝ) : Continuous (ramp h) := continuous_iff_continuousAt.mpr
  fun t => (dramp h t).continuousAt
theorem sn (h t : ℝ) : 0 ≤ speed h t := le_max_left _ _
theorem su (h t : ℝ) : speed h t ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem sl (hp : 0 < h) {t : ℝ} (ht : t ≤ 0) : speed h t = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)))
theorem sr (hp : 0 < h) {t : ℝ} (ht : h ≤ t) : speed h t = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)))

theorem increasing (h : ℝ) : Monotone (ramp h) :=
  monotone_of_hasDerivAt_nonneg (dramp h) (sn h)

theorem left (hp : 0 < h) {t : ℝ} (ht : t ≤ 0) : ramp h t = 0 := by
  rw [ramp, intervalIntegral.integral_symm]
  have he : EqOn (speed h) (fun _ => 0) (uIcc t 0) := by
    rw [uIcc_of_le ht]; exact fun _ hu => sl hp hu.2
  rw [intervalIntegral.integral_congr he]; simp

theorem right (hp : 0 < h) {t : ℝ} (ht : h ≤ t) : ramp h t = ramp h h := by
  have he : EqOn (speed h) (fun _ => 0) (uIcc h t) := by
    rw [uIcc_of_le ht]; exact fun _ hu => sr hp hu.1
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals
    ((cspeed h).intervalIntegrable 0 h) ((cspeed h).intervalIntegrable h t),
    intervalIntegral.integral_congr he]
  simp [ramp]

theorem height (hp : 0 < h) : 19/20*h ≤ ramp h h := by
  have he : EqOn (speed h) (fun _ => 1) (uIcc (h/40) (39*h/40)) := by
    rw [uIcc_of_le (by linarith)]
    intro t ht
    unfold speed
    rw [min_eq_left (le_min ((le_div_iff₀ hp).mpr (by linarith [ht.1]))
      ((le_div_iff₀ hp).mpr (by linarith [ht.2]))), max_eq_right zero_le_one]
  have hc := increasing h (show 39*h/40 ≤ h by linarith)
  have hh := increasing h (show 0 ≤ h/40 by linarith)
  rw [left hp le_rfl] at hh
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((cspeed h).intervalIntegrable 0 (h/40)) ((cspeed h).intervalIntegrable (h/40) (39*h/40))
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold ramp at *
  linarith

theorem range_bound (hp : 0 < h) (t : ℝ) : 0 ≤ ramp h t ∧ ramp h t ≤ ramp h h := by
  constructor
  · rcases le_total t 0 with ht|ht
    · rw [left hp ht]
    · simpa only [left hp le_rfl] using increasing h ht
  · rcases le_total t h with ht|ht
    · exact increasing h ht
    · exact (right hp ht).le

theorem contraction (hp : 0 < h) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    |t - ramp h (t-a)| + |ramp h (t-a)| = |t| := by
  by_cases ht : t-a ≤ 0
  · simp [left hp ht]
  have hu : ramp h (t-a) ≤ t-a := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) (le_of_not_ge ht)
      ((cspeed h).intervalIntegrable 0 (t-a)) (intervalIntegrable_const (c := (1:ℝ)))
      (fun u _ => su h u)
    simpa [ramp] using hh
  rw [abs_of_nonneg (by linarith : 0 ≤ t-ramp h (t-a)),
    abs_of_nonneg (range_bound hp _).1, abs_of_nonneg (by linarith : 0 ≤ t)]
  ring

/-- At most one open strip is active. -/
theorem sum_speed (hp : 0 < h) (N : ℕ) (t : ℝ) :
    ∑ j ∈ Finset.range N, speed h (t-(j:ℝ)*h) ≤ if 0 < t then 1 else 0 := by
  induction N with
  | zero => simp; split <;> norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases le_total t ((N:ℝ)*h) with ht|ht
    · rwa [sl hp (sub_nonpos.mpr ht),add_zero]
    have hz : ∑ j ∈ Finset.range N, speed h (t-(j:ℝ)*h) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hh : (j:ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
      exact sr hp (by nlinarith)
    rw [hz, zero_add]
    split
    · exact su _ _
    · rw [sl hp (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hp.le; linarith)]

theorem sum_sq (hp : 0 < h) (N : ℕ) (t : ℝ) (ht : t ≤ (N:ℝ)*h) :
    ramp h h ^ 2 * (t-h) ≤ h * ∑ j ∈ Finset.range N, ramp h (t-(j:ℝ)*h) ^ 2 := by
  induction N generalizing t with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty, mul_zero] at *
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero] at ht ⊢
    by_cases h1 : t ≤ h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)).trans (by positivity)
    rw [right hp (le_of_not_ge h1)]
    simp_rw [show ∀ j : ℕ, t - ((j:ℝ)+1)*h = (t-h) - j*h by intro; ring]
    linarith [ih (t-h) (by linarith)]
end Band

end Face
end CubeLocal
