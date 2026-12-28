-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory CubeLocal

namespace Midpoint

private theorem sq_le_self {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : x^2 ≤ x := by
  rw [sq]
  exact mul_le_of_le_one_right hx hx'

/-- The final dichotomy in Section 11. Here s is the sum of the quartile deficits,
and v the sum of variances. -/
theorem quartile_dichotomy {p n s v k : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (hv : 0 ≤ v) (hk : 0 < k)
    (hbound : p ≤ s + 3 * Real.sqrt (n*v)) (hs : k * s / n^2 ≤ v) :
    min (k/2) (1/36) * min (p^2/n) (p/n^2) ≤ v := by
  by_cases h : p/2 ≤ s
  · calc
      _ ≤ k / 2 * (p/n^2) := by
        exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
          (le_min (by positivity) (by positivity)) (by positivity)
      _ = k * (p/2) / n^2 := by ring
      _ ≤ k * s / n^2 := by gcongr
      _ ≤ v := hs
  · have h1 : p ≤ 6 * Real.sqrt (n*v) := by linarith
    have h2 := pow_le_pow_left₀ hp h1 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hn.le hv)] at h2
    calc
      _ ≤ 1 / 36 * (p^2/n) := by
        exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
          (le_min (by positivity) (by positivity)) (by positivity)
      _ ≤ v := by rw [← mul_div_assoc, div_le_iff₀ hn]; nlinarith

/-- Both branches of the lower bound dominate the exceptional set error
when n p³ is small. -/
theorem tenth_error {p n δ : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ : δ ≤ 1) (hs : n*p^3 ≤ δ) :
    n*p^10 ≤ δ * min (p^2/n) (p/n^2) := by
  have h0 : 0 ≤ n*p^3 := by positivity
  have h1 : n*p^3 ≤ 1 := hs.trans hδ
  have h2 : (n*p^3)^2 ≤ δ := (sq_le_self h0 h1).trans hs
  have h3 : (n*p^3)^3 ≤ δ := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg _) h1).trans h2
  rw [mul_min_of_nonneg _ _ (h0.trans hs)]
  refine le_min ?_ ?_
  · rw [← mul_div_assoc, le_div_iff₀ hn]
    calc
      _ = (n*p^3)^2 * p^2 * p^2 := by ring
      _ ≤ (n*p^3)^2 * p^2 := mul_le_of_le_one_right (by positivity)
        ((sq_le_self hp hp1).trans hp1)
      _ ≤ δ * p^2 := by gcongr
  · rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hn)]
    convert mul_le_mul_of_nonneg_right h3 hp using 1
    ring

theorem third_range {p n r : ℝ} (hn : 1 ≤ n) (hp : 0 ≤ p)
    (hr : r ≤ 1) (hs : p ≤ r / n ^ (1/3 : ℝ)) :
    p ≤ r ∧ n*p^3 ≤ r := by
  have hc : 1 ≤ n ^ (1/3 : ℝ) := Real.one_le_rpow hn (by norm_num)
  have h := (le_div_iff₀ (by linarith : 0 < n ^ (1/3 : ℝ))).mp hs
  have hp' := (le_mul_of_one_le_right hp hc).trans h
  have he : (n ^ (1/3 : ℝ)) ^ 3 = n := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (show 0 ≤ n by linarith) (by decide : (3:ℕ) ≠ 0)
  have ht := pow_le_pow_left₀ (mul_nonneg hp (by linarith : 0 ≤ n ^ (1/3 : ℝ))) h 3
  rw [mul_pow, he, mul_comm] at ht
  refine ⟨hp', ht.trans ?_⟩
  have hr0 := hp.trans hp'
  rw [pow_succ]
  exact (mul_le_of_le_one_right (sq_nonneg _) hr).trans (sq_le_self hr0 hr)

theorem fourth_error {p n δ : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    (hδ : δ ≤ 1) (hs : p ≤ δ/n) :
    n*p^4 ≤ δ * (p^2/n) ∧ min (p^2/n) (p/n^2) = p^2/n := by
  have h := (le_div_iff₀ hn).mp hs
  have hsq := (sq_le_self (mul_nonneg hp hn.le) (h.trans hδ)).trans h
  constructor
  · rw [← mul_div_assoc, le_div_iff₀ hn]
    convert mul_le_mul_of_nonneg_right hsq (sq_nonneg p) using 1
    ring
  · apply min_eq_left
    rw [div_le_div_iff₀ hn (sq_pos_of_pos hn)]
    have := mul_le_mul_of_nonneg_left (h.trans hδ) (mul_nonneg hp hn.le)
    nlinarith

theorem absorb {d v a b cost δ C : ℝ} (ha : 0 < a) (hc : 0 < C)
    (hv : b * δ ≤ v)
    (herr : cost ≤ a * b / (2*C) * δ) (hd : a * v - C * cost ≤ d) :
    a/2 * v ≤ d ∧ a/2 * b * δ ≤ a/2 * v := by
  have he := mul_le_mul_of_nonneg_left herr hc.le
  rw [show C * (a * b / (2*C) * δ) = a/2 * b * δ by field_simp] at he
  have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ a/2 by positivity)
  rw [← mul_assoc] at h
  exact ⟨by linarith, h⟩

/-- The variance part of Theorem 11.1. -/
def SliceBound : Prop :=
  ∃ r k : ℝ, 0 < r ∧ 0 < k ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
    Body K → K ⊆ cube n → unconditional K → contacts K → 0 < loss K → loss K ≤ r →
    k * min (loss K ^ 2 / n) (loss K / (n : ℝ)^2) ≤ V K

/-- The exceptional set estimate with an arbitrary exponent. -/
def ExceptionalBound (j : ℕ) : Prop :=
  ∃ r a C : ℝ, 0 < r ∧ 0 < a ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
    Body K → K ⊆ cube n → unconditional K → loss K ≤ r →
    a * V K - C * n * loss K ^ j ≤ deficit K

theorem quartiles_of_bounds (hs : SliceBound) (he : ExceptionalBound 4) : Quartiles := by
  obtain ⟨r, k, hr, hk, slice⟩ := hs
  obtain ⟨u, a, C, hu, ha, hc, ex⟩ := he
  let t := min (min u r) (min 1 (a*k/(2*C)))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨r, k, t, a/2, a/2*k, hr, hk, ht, by positivity, by positivity, ?_⟩
  intro n hn K hK hQ huK hax hp
  refine ⟨slice n hn K hK hQ huK hax hp, fun hp' => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have sm : loss K ≤ t := hp'.trans (div_le_self ht.le hn')
  have hsmall := le_min_iff.mp (show loss K ≤ min u r from sm.trans (min_le_left _ _))
  have h := le_min_iff.mp (show t ≤ min 1 (a*k/(2*C)) from min_le_right _ _)
  obtain ⟨herr, hmin⟩ := fourth_error (by linarith : (0:ℝ) < n) hp.le h.1 hp'
  have hv := slice n hn K hK hQ huK hax hp hsmall.2
  rw [hmin] at hv
  have hd := ex n hn K hK hQ huK hsmall.1
  rw [mul_assoc C] at hd
  rw [mul_div_assoc]
  exact absorb ha hc hv (herr.trans (mul_le_mul_of_nonneg_right h.2 (by positivity))) hd

theorem higher_of_bounds (hs : SliceBound) (he : ExceptionalBound 10) :
    HigherMomentRange := by
  obtain ⟨r, k, hr, hk, slice⟩ := hs
  obtain ⟨u, a, C, hu, ha, hc, ex⟩ := he
  let t := min (min u r) (min 1 (a*k/(2*C)))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨u, a, C, t, a/2, a/2*k, hu, ha, hc, ht, by positivity, by positivity, ?_⟩
  intro n hn K hK hQ huK
  refine ⟨ex n hn K hK hQ huK, fun hax hp hp' => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := le_min_iff.mp (show t ≤ min 1 (a*k/(2*C)) from min_le_right _ _)
  obtain ⟨sm, hs⟩ := third_range hn' hp.le h.1 hp'
  have hsmall := le_min_iff.mp (show loss K ≤ min u r from sm.trans (min_le_left _ _))
  have herr := tenth_error (by linarith : (0:ℝ) < n) hp.le (sm.trans h.1) h.1 hs
  have hv := slice n hn K hK hQ huK hax hp hsmall.2
  have hd := ex n hn K hK hQ huK hsmall.1
  rw [mul_assoc C] at hd
  exact absorb ha hc hv (herr.trans (mul_le_mul_of_nonneg_right h.2
    (le_min (by positivity) (by positivity)))) hd

/-- The contact conclusion of Theorem 10.1 follows in a stronger form
from the slice bound. The proof of that bound uses no mixture estimate. -/
theorem mixtures_of_bounds (hs : SliceBound) (he : ExceptionalBound 4)
    (hi : ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
      Body K → K ⊆ cube n → unconditional K →
      ∀ τ : Space n, (∀ j, 0 ≤ τ j ∧ τ j < 1) →
      (∑ j, τ j * L (τ j)) ≤ ε →
      Set.Icc (fun j => -1 + τ j) (fun j => 1 - τ j) ⊆ K → a * V K ≤ deficit K) :
    Mixtures := by
  obtain ⟨_, _, r, b, d, _, _, hr, hb, hd, bounds⟩ := quartiles_of_bounds hs he
  obtain ⟨u, a, C, hu, ha, hc, ex⟩ := he
  obtain ⟨t, ε, ht, hε, box⟩ := hi
  refine ⟨min a t, C, u, r, b, d, ε, lt_min ha ht, hc, hu, hr, hb, hd, hε, ?_⟩
  intro n hn K hK hQ huK
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hv : 0 ≤ V K := by
    unfold V variance
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨fun hp => le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (min_le_left a t) hv) le_rfl)
    (ex n hn K hK hQ huK hp), ?_, ?_⟩
  · intro hax hp hp'
    have hn0 : (0:ℝ) < n := by linarith
    have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have hn3 : (n:ℝ) ≤ (n:ℝ)^3 := by
      rw [pow_succ]
      exact le_mul_of_one_le_left hn0.le (by linarith)
    have hsmall : loss K ≤ r / n := hp'.trans (by gcongr)
    have h := (bounds n hn K hK hQ huK hax hp).2 hsmall
    exact ⟨h.1, le_trans (by gcongr) h.2, by positivity⟩
  · intro τ hτ hsum hin
    exact (mul_le_mul_of_nonneg_right (min_le_right a t) hv).trans
      (box n hn K hK hQ huK τ hτ hsum hin)

end Midpoint
