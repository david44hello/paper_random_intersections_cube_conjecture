-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.TraceSquare
public import Midpoint.ScalarDelta
public import Midpoint.GaussianTail
public import Midpoint.ExpansionBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {M : Mat n}

theorem delta_eq_sum (hM : M.PosDef) :
    deltaMatrix M = ∑ i, remainder (hM.1.eigenvalues i) := by
  have ht : M.trace = ∑ i, hM.1.eigenvalues i := by
    simpa using hM.1.trace_eq_sum_eigenvalues
  have hd : M.det = ∏ i, hM.1.eigenvalues i := by
    simpa using hM.1.det_eq_prod_eigenvalues
  simp [deltaMatrix, ht, hd, Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne'),
    remainder, Finset.sum_sub_distrib]

theorem delta_nonneg (hM : M.PosDef) : 0 ≤ deltaMatrix M := by
  rw [delta_eq_sum hM]
  exact Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))

theorem trace_sq_bound (hM : M.PosDef) :
    Matrix.trace ((M-1)^2) ≤ 8 * (deltaMatrix M + deltaMatrix M ^ 2) := by
  let f := fun i => remainder (hM.1.eigenvalues i)
  have hf (i) : 0 ≤ f i := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i))
  have hb (i) : f i ≤ deltaMatrix M := by
    rw [delta_eq_sum hM]
    exact Finset.single_le_sum (f := f) (fun j _ => hf j) (Finset.mem_univ i)
  rw [trace_sq M hM]
  calc
    _ ≤ ∑ i, 8 * (f i + deltaMatrix M * f i) := by
      refine Finset.sum_le_sum fun i _ => (sq_control (hM.eigenvalues_pos i)).trans ?_
      change 8 * (f i + f i ^ 2) ≤ _
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hb i) (hf i))) (by norm_num)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        show ∑ i, f i = deltaMatrix M from (delta_eq_sum hM).symm, sq]

theorem delta_quadratic (hM : M.PosDef) (ht : Matrix.trace ((M-1)^2) ≤ 1/4) :
    deltaMatrix M ≤ 2 * Matrix.trace ((M-1)^2) := by
  rw [trace_sq M hM] at ht
  rw [delta_eq_sum hM, trace_sq M hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => remainder_quadratic ?_
  have h := (Finset.single_le_sum
    (f := fun j => (hM.1.eigenvalues j - 1)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans ht
  nlinarith [sq_nonneg (hM.1.eigenvalues i - 1/2)]

theorem event_trace_sq_bound {A : Set (Space n)}
    (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) :
    ((Face.μ n).real A)^2 * Matrix.trace ((eventMatrix A - 1)^2) ≤
      1000000000 * D ((Face.μ n).real A)^2 := by
  let p := (Face.μ n).real A
  have h₁ : p ≤ 1 :=
    (measureReal_mono (μ := Face.μ n) (subset_univ A)).trans_eq probReal_univ
  have hl := L_pos hp h₁
  have hx : Real.log (1/p) = L p - 1 := by
    rw [L, ite_eq_right hp.ne', Real.log_div one_ne_zero hp.ne', Real.log_one,
      Real.log_div (Real.exp_pos _).ne' hp.ne', Real.log_exp]
    ring
  have hd := event_delta hA hp
  rw [hx] at hd
  have hu : deltaMatrix (eventMatrix A) ≤ 10000 * L p := by linarith
  have hs := pow_le_pow_left₀ (delta_nonneg (event_pos hp)) hu 2
  have hb := trace_sq_bound (event_pos hp)
  have ht : Matrix.trace ((eventMatrix A - 1)^2) ≤ 1000000000 * L p ^ 2 := by
    nlinarith only [hb, hu, hs, mul_nonneg (show 0 ≤ L p by linarith)
      (sub_nonneg.mpr hl), sq_nonneg (L p)]
  rw [D_eq, mul_pow]
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg p)).trans_eq (by ring)

variable {K : Set (Space n)}

theorem event_cov (hK : Body K) (hq : K ⊆ cube n) :
    eventMatrix K = (3 : ℝ) • cov (unif K) := by
  ext i j
  rw [eventMatrix, Matrix.of_apply, mass_loss hK hq, loss, sub_sub_cancel,
    integral_cube_restrict hK.compact.measurableSet hq,
    Matrix.smul_apply, smul_eq_mul, RadialGap.cov_entry hK]
  have hp := hK.vol_pos
  field_simp

/-- The conditional second moments of the body and the missing set recover the cube. -/
theorem event_split (hK : Body K) (hq : K ⊆ cube n) (hp : 0 < loss K) :
    (1-loss K) • eventMatrix K + loss K • eventMatrix (cube n \ K) = 1 := by
  have hd := sub_pos.mpr (loss_lt_one hK)
  have hc : eventMatrix (cube n) = 1 := by
    rw [event_cov (cube_body n) Subset.rfl, cov_cube, smul_smul]
    norm_num
  have hμ : (Face.μ n).real (cube n) = 1 := by
    rw [mass_loss (cube_body n) Subset.rfl, loss, sub_sub_cancel, cube_vol, div_self (by positivity)]
  rw [← hc]
  ext i j
  have hi : Integrable (fun x : Space n => x i * x j) (Face.μ n) := Face.int (by fun_prop)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, eventMatrix, Matrix.of_apply,
    mass_loss hK hq, mass_hole hK hq, hμ, setIntegral_sdiff hK.compact.measurableSet hi.integrableOn hq]
  field_simp
  ring

theorem trace_sq_transfer {S T : Mat n} {p : ℝ} (h : (1-p) • S + p • T = 1) :
    (1-p)^2 * Matrix.trace ((S-1)^2) = p^2 * Matrix.trace ((T-1)^2) := by
  have e : (1-p) • (S-1) = -(p • (T-1)) := by
    rw [← add_eq_zero_iff_eq_neg, smul_sub, smul_sub, sub_add_sub_comm, h, ← add_smul,
      sub_add_cancel, one_smul, sub_self]
  have eq := congrArg (fun M : Mat n => Matrix.trace (M^2)) e
  simpa only [neg_sq, smul_pow, Matrix.trace_smul, smul_eq_mul] using eq

theorem loss_le_D {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : p ≤ D p := by
  rw [D_eq]
  exact le_mul_of_one_le_right hp.le (L_pos hp hp')

theorem weighted_delta (hK : Body K) (hq : K ⊆ cube n) (hp : 0 < loss K) :
    (1-loss K) * deltaMatrix (eventMatrix K) ≤
      1000000000000000000 * D (loss K)^2 := by
  have hd := sub_pos.mpr (loss_lt_one hK)
  have hk : 0 < (Face.μ n).real K := (mass_loss hK hq).symm ▸ hd
  have hpD := loss_le_D hp (loss_lt_one hK).le
  have hD := hp.trans_le hpD
  rcases le_total (D (loss K)) (1/10000000) with hs | hs
  · have hhole : 0 < (Face.μ n).real (cube n \ K) := by rwa [mass_hole hK hq]
    have ht := event_trace_sq_bound
      ((cube_body n).compact.measurableSet.diff hK.compact.measurableSet) hhole
    rw [mass_hole hK hq, ← trace_sq_transfer (event_split hK hq hp)] at ht
    have hsq : Matrix.trace ((eventMatrix K-1)^2) ≤ 4000000000 * D (loss K)^2 := by
      apply (mul_le_mul_iff_right₀ (pow_pos hd 2)).mp
      refine ht.trans ?_
      have hd' := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num)
        (show 1/2 ≤ 1-loss K by linarith) 2
      nlinarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg (D (loss K)))]
    have hsmall : Matrix.trace ((eventMatrix K-1)^2) ≤ 1/4 := by
      nlinarith only [hsq, pow_le_pow_left₀ hD.le hs 2]
    have hpos := event_pos hk
    refine (mul_le_of_le_one_left (delta_nonneg hpos) (sub_le_self _ hp.le)).trans ?_
    exact (delta_quadratic hpos hsmall).trans (by linarith [sq_nonneg (D (loss K))])
  · have ht := event_delta hK.compact.measurableSet hk
    rw [mass_loss hK hq] at ht
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (show 0 < 1/(1-loss K) by positivity)) hd.le
    rw [mul_sub, mul_one, mul_one_div_cancel hd.ne'] at hl
    have he := pow_le_pow_left₀ (by norm_num) hs 2
    linarith only [mul_le_mul_of_nonneg_left ht hd.le, hl, he, hd]

end Midpoint
