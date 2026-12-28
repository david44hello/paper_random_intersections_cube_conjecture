-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma cube_eq_pi (n : ℕ) :
    cube n = Set.univ.pi (fun _ : Fin n => Icc (-1 : ℝ) 1) := by
  ext x
  simp only [cube, mem_Icc, mem_univ_pi, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private lemma vol_cube (n : ℕ) : vol (cube n) = (2 : ℝ) ^ n := by
  change (volume (Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ : Fin n => (1 : ℝ)))).toReal =
    (2 : ℝ) ^ n
  rw [Real.volume_Icc_pi_toReal]
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num]
  · intro _
    norm_num

private lemma integral_pi_prod (n : ℕ) (g : Fin n → ℝ → ℝ) :
    (∫ x : Space n, ∏ i : Fin n, g i (x i)) = ∏ i : Fin n, ∫ t : ℝ, g i t :=
  MeasureTheory.integral_fintype_prod_eq_prod g

private lemma integral_u_one :
    (∫ t : ℝ, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 1 := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_const, smul_eq_mul]
  norm_num

private lemma integral_u_id :
    (∫ t : ℝ, t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 0 := by
  have h : (fun t : ℝ => t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) =
      fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s) t * (2 : ℝ)⁻¹ := by
    ext t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [h, integral_mul_const, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

private lemma integral_u_sq :
    (∫ t : ℝ, t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) = 1 / 3 := by
  have h : (fun t : ℝ => t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t) =
      fun t : ℝ => (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => s ^ 2) t * (2 : ℝ)⁻¹ := by
    ext t
    by_cases ht : t ∈ Icc (-1 : ℝ) 1 <;> simp [ht]
  rw [h, integral_mul_const, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  norm_num

private lemma unif_cube_eq_prod (n : ℕ) (x : Space n) :
    unif (cube n) x = ∏ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x k) := by
  by_cases hx : x ∈ cube n
  · have hxk : ∀ k : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x k) = (2 : ℝ)⁻¹ := by
      intro k
      have hk : x k ∈ Icc (-1 : ℝ) 1 := by
        rw [cube_eq_pi, mem_univ_pi] at hx
        exact hx k
      simp [hk]
    simp [unif, hx, vol_cube, hxk, inv_pow]
  · have hx' : ¬ ∀ k : Fin n, x k ∈ Icc (-1 : ℝ) 1 := by
      rwa [cube_eq_pi, mem_univ_pi] at hx
    obtain ⟨k, hk⟩ := not_forall.mp hx'
    have h0 : (∏ j : Fin n, (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    simp [unif, hx, h0]

private lemma integral_unif_cube (n : ℕ) : (∫ x : Space n, unif (cube n) x) = 1 := by
  simp_rw [unif_cube_eq_prod]
  rw [integral_pi_prod]
  exact Finset.prod_eq_one fun _ _ => integral_u_one

theorem cov_cube (n : ℕ) : cov (unif (cube n)) = (1/3 : ℝ) • (1 : Mat n) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    let g : Fin n → ℝ → ℝ :=
      fun k t => (if k = i then t ^ 2 else 1) * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t
    have hprod : ∀ x : Space n, x i * x i * unif (cube n) x = ∏ k : Fin n, g k (x k) := by
      intro x
      simp only [g]
      rw [Finset.prod_mul_distrib, ← unif_cube_eq_prod n x]
      simp [Finset.prod_ite_eq', sq]
    have hg : ∀ k : Fin n, (∫ t : ℝ, g k t) = if k = i then (1 / 3 : ℝ) else 1 := by
      intro k
      by_cases hk : k = i
      · subst hk
        have hfun : g k = fun t : ℝ =>
            t ^ 2 * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
          ext t
          simp [g]
        rw [hfun, integral_u_sq]
        simp
      · have hfun : g k = fun t : ℝ =>
            (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
          ext t
          simp [g, hk]
        rw [hfun, integral_u_one]
        simp [hk]
    simp only [cov, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    simp_rw [hprod]
    rw [integral_pi_prod, Finset.prod_congr rfl (fun k _ => hg k)]
    simp [Finset.prod_ite_eq']
  · let g : Fin n → ℝ → ℝ :=
      fun k t => (if k = i then t else 1) * (if k = j then t else 1) *
        (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t
    have hprod : ∀ x : Space n, x i * x j * unif (cube n) x = ∏ k : Fin n, g k (x k) := by
      intro x
      simp only [g]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← unif_cube_eq_prod n x]
      simp [Finset.prod_ite_eq']
    have hgi : (∫ t : ℝ, g i t) = 0 := by
      have hfun : g i = fun t : ℝ =>
          t * (Icc (-1 : ℝ) 1).indicator (fun _ => (2 : ℝ)⁻¹) t := by
        ext t
        simp [g, hij]
      rw [hfun, integral_u_id]
    simp only [cov, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul,
      mul_zero]
    simp_rw [hprod]
    rw [integral_pi_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hgi

theorem gap_cube (n : ℕ) : gap (unif (cube n)) = 0 := by
  have hent : entropy (unif (cube n)) = (n : ℝ) * Real.log 2 := by
    rw [entropy]
    have hfun : (fun x : Space n => unif (cube n) x * Real.log (unif (cube n) x)) =
        fun x : Space n => unif (cube n) x * Real.log (((2 : ℝ) ^ n)⁻¹) := by
      ext x
      by_cases hx : x ∈ cube n
      · simp [unif, hx, vol_cube]
      · simp [unif, hx]
    rw [hfun, integral_mul_const, integral_unif_cube, one_mul, Real.log_inv, neg_neg, Real.log_pow]
  have hdet : Real.log (cov (unif (cube n))).det = -((n : ℝ) * Real.log 3) := by
    rw [cov_cube, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, Real.log_pow,
      one_div, Real.log_inv]
    ring
  have hlog12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    have h12 : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
    rw [h12, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    rfl
  rw [gap, hent, hdet, hlog12]
  ring

end CubeLocal
