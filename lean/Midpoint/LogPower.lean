-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

private lemma log_power_exp_image :
    (fun t : ℝ => Real.exp (-t)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht
    refine ⟨Real.exp_pos _, ?_⟩
    calc
      Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  · intro hx
    refine ⟨-Real.log x, ?_, ?_⟩
    · change 0 < -Real.log x
      have hlog : Real.log x < 0 := Real.log_neg hx.1 hx.2
      linarith
    · simpa only [neg_neg] using Real.exp_log hx.1

private lemma log_power_exp_identity (n k : ℕ) (t : ℝ) :
    |-Real.exp (-t)| •
        (Real.exp (-t) ^ n * (-Real.log (Real.exp (-t))) ^ k) =
      t ^ k * Real.exp (-(((n : ℝ) + 1) * t)) := by
  have hpow : Real.exp (-t) ^ n = Real.exp ((n : ℝ) * (-t)) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ih, ← Real.exp_add]
        congr 1
        simp only [Nat.cast_succ]
        ring
  rw [Real.log_exp, neg_neg, abs_neg, abs_of_pos (Real.exp_pos (-t)),
    smul_eq_mul, hpow]
  calc
    Real.exp (-t) * (Real.exp ((n : ℝ) * (-t)) * t ^ k) =
        t ^ k * (Real.exp (-t) * Real.exp ((n : ℝ) * (-t))) := by ring
    _ = t ^ k * Real.exp (-t + (n : ℝ) * (-t)) := by
      rw [Real.exp_add]
    _ = t ^ k * Real.exp (-(((n : ℝ) + 1) * t)) := by
      rw [show -t + (n : ℝ) * (-t) = -(((n : ℝ) + 1) * t) by ring]

theorem log_power_integral (n k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * (-Real.log x) ^ k)
      (Icc (0 : ℝ) 1) ∧
    (∫ x in Icc (0 : ℝ) 1, x ^ n * (-Real.log x) ^ k) =
      (k.factorial : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hmoment :
      IntegrableOn
        (fun t : ℝ => t ^ k * Real.exp (-(((n : ℝ) + 1) * t)))
        (Ioi (0 : ℝ)) := by
    have hk : (-1 : ℝ) < (k : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := (1 : ℝ)) (s := (k : ℝ)) (b := (n : ℝ) + 1)
      hk (by norm_num) hn
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using hh
  have hvalue :
      (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(((n : ℝ) + 1) * t))) =
        (k.factorial : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (k : ℝ) + 1) (r := (n : ℝ) + 1) (by positivity) hn
    have hkcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by simp
    calc
      (∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(((n : ℝ) + 1) * t))) =
          (1 / ((n : ℝ) + 1)) ^ ((k : ℝ) + 1) *
            Real.Gamma ((k : ℝ) + 1) := by
        simpa only [add_sub_cancel_right, Real.rpow_natCast] using hg
      _ = (k.factorial : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
        rw [Real.Gamma_nat_eq_factorial, hkcast, Real.rpow_natCast]
        simp only [div_eq_mul_inv, one_mul, inv_pow, mul_comm]
  have hd (t : ℝ) :
      HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa using ((hasDerivAt_id t).neg.exp)
  have hinj : Set.InjOn (fun t : ℝ => Real.exp (-t)) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hneg : -x = -y := Real.exp_injective hxy
    linarith
  have hchange := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t _ => (hd t).hasDerivWithinAt) hinj
    (fun x : ℝ => x ^ n * (-Real.log x) ^ k)
  have hsubst := integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ)))
    (fun t _ => (hd t).hasDerivWithinAt) hinj
    (fun x : ℝ => x ^ n * (-Real.log x) ^ k)
  simp only [log_power_exp_image, log_power_exp_identity]
    at hchange hsubst
  unfold IntegrableOn
  rw [show volume.restrict (Icc (0:ℝ) 1) = volume.restrict (Ioo (0:ℝ) 1)
    from Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact ⟨hchange.mpr hmoment, hsubst.trans hvalue⟩

end Midpoint
