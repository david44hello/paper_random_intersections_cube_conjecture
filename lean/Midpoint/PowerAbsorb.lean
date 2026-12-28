-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PolyWeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

private lemma power_L_eq_one_sub_log {x : ℝ} (hx : 0 < x) : L x = 1 - Real.log x := by
  unfold L
  split_ifs with h
  · linarith
  · rw [Real.log_div (Real.exp_pos 1).ne' hx.ne', Real.log_exp]

private lemma mul_L_pow_le {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 1 ≤ (k : ℝ)) :
    t * L (t ^ k) ≤ (k : ℝ) := by
  have hinv : -Real.log t ≤ t⁻¹ - 1 := by
    have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rwa [Real.log_inv] at h1
  have hlog : (k : ℝ) * (-Real.log t) ≤ (k : ℝ) * (t⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hinv (by linarith)
  have hL_le : L (t ^ k) ≤ (k : ℝ) * t⁻¹ :=
    calc L (t ^ k)
        = 1 - Real.log (t ^ k) := power_L_eq_one_sub_log (pow_pos ht k)
      _ = 1 - (k : ℝ) * Real.log t := congrArg (fun z : ℝ => 1 - z) (Real.log_pow t k)
      _ = 1 + (k : ℝ) * (-Real.log t) := by ring
      _ ≤ 1 + (k : ℝ) * (t⁻¹ - 1) := by linarith
      _ = (k : ℝ) * t⁻¹ + (1 - (k : ℝ)) := by ring
      _ ≤ (k : ℝ) * t⁻¹ := by linarith
  calc t * L (t ^ k)
      ≤ t * ((k : ℝ) * t⁻¹) := mul_le_mul_of_nonneg_left hL_le ht.le
    _ = (k : ℝ) * (t * t⁻¹) := by ring
    _ = (k : ℝ) * 1 := congrArg (fun z : ℝ => (k : ℝ) * z) (mul_inv_cancel₀ ht.ne')
    _ = (k : ℝ) := mul_one (k : ℝ)

theorem small_loss_power (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ n p : ℝ, 2 ≤ n → 0 < p → p ≤ c/n^20 →
      C * n^(3/2:ℝ) * p^(1/10:ℝ) * L p ≤ 1 ∧
      Real.sqrt (p/n) * L (Real.sqrt (p/n)) ≤ 1/n^2 := by
  let d : ℝ := min (1 / 2) (1 / (40 * C))
  have hd_pos : 0 < d := lt_min (by norm_num) (div_pos (by norm_num) (by linarith))
  have hd_half : d ≤ 1 / 2 := min_le_left (1 / 2) (1 / (40 * C))
  have hd_C : d ≤ 1 / (40 * C) := min_le_right (1 / 2) (1 / (40 * C))
  have hc_le16 : d ^ (40 : ℕ) ≤ 1 / 16 :=
    calc d ^ (40 : ℕ)
        ≤ (1 / 2 : ℝ) ^ (40 : ℕ) := pow_le_pow_left₀ hd_pos.le hd_half 40
      _ ≤ 1 / 16 := by norm_num
  refine ⟨d ^ (40 : ℕ), pow_pos hd_pos 40, by linarith, ?_⟩
  intro n p hn hp hpc
  have hn_pos : 0 < n := by linarith
  have hn20_pos : 0 < n ^ (20 : ℕ) := pow_pos hn_pos 20
  have hp_mul : p * n ^ (20 : ℕ) ≤ d ^ (40 : ℕ) := (le_div_iff₀ hn20_pos).mp hpc
  constructor
  · let u : ℝ := n ^ (1 / 2 : ℝ)
    let t : ℝ := p ^ (1 / 40 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos (1 / 2 : ℝ)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hp (1 / 40 : ℝ)
    have hu3 : u ^ (3 : ℕ) = n ^ (3 / 2 : ℝ) :=
      calc (n ^ (1 / 2 : ℝ)) ^ (3 : ℕ)
          = (n ^ (1 / 2 : ℝ)) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ 3).symm
        _ = n ^ ((1 / 2 : ℝ) * ((3 : ℕ) : ℝ)) :=
            (Real.rpow_mul hn_pos.le (1 / 2) ((3 : ℕ) : ℝ)).symm
        _ = n ^ (3 / 2 : ℝ) := congrArg (fun z : ℝ => n ^ z) (by norm_num)
    have hu40 : u ^ (40 : ℕ) = n ^ (20 : ℕ) :=
      calc (n ^ (1 / 2 : ℝ)) ^ (40 : ℕ)
          = (n ^ (1 / 2 : ℝ)) ^ ((40 : ℕ) : ℝ) := (Real.rpow_natCast _ 40).symm
        _ = n ^ ((1 / 2 : ℝ) * ((40 : ℕ) : ℝ)) :=
            (Real.rpow_mul hn_pos.le (1 / 2) ((40 : ℕ) : ℝ)).symm
        _ = n ^ ((20 : ℕ) : ℝ) := congrArg (fun z : ℝ => n ^ z) (by norm_num)
        _ = n ^ (20 : ℕ) := Real.rpow_natCast n 20
    have ht4 : t ^ (4 : ℕ) = p ^ (1 / 10 : ℝ) :=
      calc (p ^ (1 / 40 : ℝ)) ^ (4 : ℕ)
          = (p ^ (1 / 40 : ℝ)) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ 4).symm
        _ = p ^ ((1 / 40 : ℝ) * ((4 : ℕ) : ℝ)) :=
            (Real.rpow_mul hp.le (1 / 40) ((4 : ℕ) : ℝ)).symm
        _ = p ^ (1 / 10 : ℝ) := congrArg (fun z : ℝ => p ^ z) (by norm_num)
    have ht40 : t ^ (40 : ℕ) = p :=
      calc (p ^ (1 / 40 : ℝ)) ^ (40 : ℕ)
          = (p ^ (1 / 40 : ℝ)) ^ ((40 : ℕ) : ℝ) := (Real.rpow_natCast _ 40).symm
        _ = p ^ ((1 / 40 : ℝ) * ((40 : ℕ) : ℝ)) :=
            (Real.rpow_mul hp.le (1 / 40) ((40 : ℕ) : ℝ)).symm
        _ = p ^ (1 : ℝ) := congrArg (fun z : ℝ => p ^ z) (by norm_num)
        _ = p := Real.rpow_one p
    have hut40 : (u * t) ^ (40 : ℕ) ≤ d ^ (40 : ℕ) :=
      calc (u * t) ^ (40 : ℕ)
          = t ^ (40 : ℕ) * u ^ (40 : ℕ) := by ring
        _ = p * u ^ (40 : ℕ) := congrArg (fun z : ℝ => z * u ^ (40 : ℕ)) ht40
        _ = p * n ^ (20 : ℕ) := congrArg (fun z : ℝ => p * z) hu40
        _ ≤ d ^ (40 : ℕ) := hp_mul
    have hut_le : u * t ≤ d :=
      le_of_pow_le_pow_left₀ (by norm_num : (40 : ℕ) ≠ 0) hd_pos.le hut40
    have hd1 : d ≤ 1 := by linarith
    have hd2 : d * d ≤ 1 :=
      calc d * d
          ≤ 1 * d := mul_le_mul_of_nonneg_right hd1 hd_pos.le
        _ ≤ 1 := by linarith
    have hd3_le : d ^ (3 : ℕ) ≤ d :=
      calc d ^ (3 : ℕ)
          = d * (d * d) := by ring
        _ ≤ d * 1 := mul_le_mul_of_nonneg_left hd2 hd_pos.le
        _ = d := mul_one d
    have htL : t * L p ≤ 40 :=
      calc t * L p
          = t * L (t ^ (40 : ℕ)) := congrArg (fun z : ℝ => t * L z) ht40.symm
        _ ≤ ((40 : ℕ) : ℝ) := mul_L_pow_le ht_pos 40 (by norm_num)
        _ = 40 := by norm_num
    have hut_nonneg : 0 ≤ u * t := mul_nonneg hu_pos.le ht_pos.le
    have hCut3_nonneg : 0 ≤ C * (u * t) ^ (3 : ℕ) :=
      mul_nonneg hC.le (pow_nonneg hut_nonneg 3)
    have hdC_mul : d * (40 * C) ≤ 1 :=
      (le_div_iff₀ (by linarith : 0 < 40 * C)).mp hd_C
    calc C * n ^ (3 / 2 : ℝ) * p ^ (1 / 10 : ℝ) * L p
        = C * u ^ (3 : ℕ) * p ^ (1 / 10 : ℝ) * L p :=
            congrArg (fun z : ℝ => C * z * p ^ (1 / 10 : ℝ) * L p) hu3.symm
      _ = C * u ^ (3 : ℕ) * t ^ (4 : ℕ) * L p :=
            congrArg (fun z : ℝ => C * u ^ (3 : ℕ) * z * L p) ht4.symm
      _ = (C * (u * t) ^ (3 : ℕ)) * (t * L p) := by ring
      _ ≤ (C * (u * t) ^ (3 : ℕ)) * 40 :=
            mul_le_mul_of_nonneg_left htL hCut3_nonneg
      _ = (40 * C) * (u * t) ^ (3 : ℕ) := by ring
      _ ≤ (40 * C) * d ^ (3 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hut_nonneg hut_le 3) (by linarith)
      _ ≤ (40 * C) * d :=
            mul_le_mul_of_nonneg_left hd3_le (by linarith)
      _ = d * (40 * C) := by ring
      _ ≤ 1 := hdC_mul
  · let x : ℝ := Real.sqrt (p / n)
    let s : ℝ := Real.sqrt x
    have hpn_pos : 0 < p / n := div_pos hp hn_pos
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hpn_pos
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
    have hx_sq : x ^ (2 : ℕ) = p / n := Real.sq_sqrt hpn_pos.le
    have hs_sq : s ^ (2 : ℕ) = x := Real.sq_sqrt hx_pos.le
    have hsL : s * L x ≤ 2 :=
      calc s * L x
          = s * L (s ^ (2 : ℕ)) := congrArg (fun z : ℝ => s * L z) hs_sq.symm
        _ ≤ ((2 : ℕ) : ℝ) := mul_L_pow_le hs_pos 2 (by norm_num)
        _ = 2 := by norm_num
    have hxL : x * L x ≤ 2 * s :=
      calc x * L x
          = s ^ (2 : ℕ) * L x := congrArg (fun z : ℝ => z * L x) hs_sq.symm
        _ = s * (s * L x) := by ring
        _ ≤ s * 2 := mul_le_mul_of_nonneg_left hsL hs_pos.le
        _ = 2 * s := by ring
    have hn1 : 1 ≤ n := by linarith
    have hn13 : 1 ≤ n ^ (13 : ℕ) := one_le_pow₀ hn1
    have hn7_nonneg : 0 ≤ 16 * p * n ^ (7 : ℕ) :=
      mul_nonneg (by linarith) (pow_nonneg hn_pos.le 7)
    have hpow4 : (2 * s * n ^ (2 : ℕ)) ^ (4 : ℕ) ≤ (1 : ℝ) ^ (4 : ℕ) :=
      calc (2 * s * n ^ (2 : ℕ)) ^ (4 : ℕ)
          = 16 * ((s ^ (2 : ℕ)) ^ (2 : ℕ) * n) * n ^ (7 : ℕ) := by ring
        _ = 16 * (x ^ (2 : ℕ) * n) * n ^ (7 : ℕ) :=
            congrArg (fun z : ℝ => 16 * (z ^ (2 : ℕ) * n) * n ^ (7 : ℕ)) hs_sq
        _ = 16 * ((p / n) * n) * n ^ (7 : ℕ) :=
            congrArg (fun z : ℝ => 16 * (z * n) * n ^ (7 : ℕ)) hx_sq
        _ = 16 * p * n ^ (7 : ℕ) :=
            congrArg (fun z : ℝ => 16 * z * n ^ (7 : ℕ)) (div_mul_cancel₀ p hn_pos.ne')
        _ = (16 * p * n ^ (7 : ℕ)) * 1 := by ring
        _ ≤ (16 * p * n ^ (7 : ℕ)) * n ^ (13 : ℕ) :=
            mul_le_mul_of_nonneg_left hn13 hn7_nonneg
        _ = 16 * (p * n ^ (20 : ℕ)) := by ring
        _ ≤ 16 * d ^ (40 : ℕ) :=
            mul_le_mul_of_nonneg_left hp_mul (by norm_num)
        _ ≤ 16 * (1 / 16) :=
            mul_le_mul_of_nonneg_left hc_le16 (by norm_num)
        _ = (1 : ℝ) ^ (4 : ℕ) := by norm_num
    have h2sn2 : 2 * s * n ^ (2 : ℕ) ≤ 1 :=
      le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) hpow4
    have h2s : 2 * s ≤ 1 / n ^ (2 : ℕ) :=
      (le_div_iff₀ (pow_pos hn_pos 2)).mpr h2sn2
    exact hxL.trans h2s

theorem polynomial_of_expansion (h : Expansion) : PolynomialRange := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨c,hc,hc',hs⟩ := small_loss_power (1040*C) (by positivity)
  refine ⟨c,1/1040,hc,by norm_num,?_⟩
  intro n hn K hK hq hu hax hp hp'
  have hk : Inside K := ⟨hK,hq,hu⟩
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hs' : loss K ≤ 1/2 := hp'.trans ((div_le_self hc.le
    (one_le_pow₀ (by linarith))).trans hc')
  obtain ⟨h₁,h₂⟩ := hs n (loss K) hn' hp hp'
  rw [← D_eq] at h₂
  have hm := poly_M hn hk hax hp hs' h₂
  have he := (abs_le.mp ((hh n hn K hK hq hs').2 hu)).1
  have h₀ : 0 ≤ L (loss K) := by linarith [L_pos hp (by linarith)]
  have hb : C * loss K^(8/5:ℝ) * L (loss K)^2 ≤
      (1:ℝ)/1040 / (n:ℝ)^(3/2:ℝ) * loss K^(3/2:ℝ) * L (loss K) := by
    rw [show (8/5:ℝ) = 1/10+3/2 by norm_num,Real.rpow_add hp,
      div_mul_eq_mul_div (1/1040:ℝ),div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ loss K^(3/2:ℝ)*L (loss K) by positivity)]
  have hpos : 0 ≤ M K := (show (0:ℝ) ≤ C * loss K^(8/5:ℝ) * L (loss K)^2 by positivity).trans
    (hb.trans hm)
  have hd : 2*M K ≤ 2*M K/(1-loss K) :=
    (le_div_iff₀ (sub_pos.mpr (loss_lt_one hK))).mpr
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ hp.le))
  linarith

end Midpoint
