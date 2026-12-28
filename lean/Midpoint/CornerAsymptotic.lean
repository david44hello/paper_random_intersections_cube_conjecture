-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerScore

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint
variable {n : ℕ}

def cutScale (a : ℝ) := a^3 * Real.log (1/a)

theorem cutScale_pos {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) : 0 < cutScale a :=
  mul_pos (by positivity) (Real.log_pos ((one_lt_div ha).mpr (by linarith)))

theorem small_cut : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1/2 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with a ha hb
  exact ⟨ha,hb⟩

theorem log_inv_limit : Tendsto (fun a : ℝ => Real.log (1/a)) (𝓝[>] 0) atTop := by
  simp_rw [one_div,Real.log_inv]
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem cutScale_limit : Tendsto (fun a : ℝ => cutScale a / a^2) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((Real.continuous_mul_log.tendsto 0).neg).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [zero_mul,neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [small_cut] with a ha
  have h := ha.1
  rw [cutScale,one_div,Real.log_inv]
  field_simp

theorem cut_ratio_limit {f g h : ℝ → ℝ} {c C : ℝ}
    (hg : ∀ a, 0 < a → a ≤ 1/2 → 0 < g a)
    (he : ∀ a, 0 < a → a ≤ 1/2 → |f a - c*g a| ≤ C * h a)
    (ht : Tendsto (fun a => h a / g a) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a => f a / g a) (𝓝[>] 0) (𝓝 c) := by
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hu
  filter_upwards [small_cut] with a ha
  have hp := hg a ha.1 ha.2
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (g a) c,abs_div,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (he a ha.1 ha.2) hp.le

theorem G_cut_limit (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun a => G (cut i j a) / a^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  obtain ⟨C,hC,h⟩ := uniform_linearization (Fin.pos i)
  refine cut_ratio_limit (h := fun a => a^3) (C := C+3) (fun a ha _ => by positivity) ?_ ?_
  · intro a ha ha'
    have h₁ := h _ (cut_body i j ha') (cut_sub i j a)
    rw [cut_loss i j hij ha.le ha'] at h₁
    refine (abs_sub_le _ (firstOrder (cut i j a)) _).trans ?_
    rw [show (1:ℝ)/2 * a^2 = a^2/2 by ring]
    have hc : (a^2/4)^2 ≤ a^3 := by
      linarith [show 0 ≤ a^3 by positivity,mul_le_of_le_one_right (show 0 ≤ a^3 by positivity) (show a ≤ 1 by linarith)]
    linarith [firstOrder_cut i j hij ha ha',mul_le_mul_of_nonneg_left hc hC.le]
  · refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [small_cut] with a ha
    have h := ha.1
    change a = _
    field_simp

theorem small_power_cut {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    (a^2/4)^(7/4:ℝ) ≤ a^3 := by
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ a^2/4)
    (div_le_self (by positivity : 0 ≤ a^2) (by norm_num : (1:ℝ) ≤ 4)) (by norm_num : (0:ℝ) ≤ 7/4)
  refine h.trans ?_
  rw [← Real.rpow_natCast_mul ha.le,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge ha (by linarith) (by norm_num)

theorem scaled_cut_limit (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun a => (1-loss (cut i j a))^2 * deficit (cut i j a) / cutScale a)
      (𝓝[>] 0) (𝓝 2) := by
  obtain ⟨C,hC,h⟩ := fixed_expansion (Fin.pos i)
  refine cut_ratio_limit (h := fun a => a^3) (C := C+18) (fun _ => cutScale_pos) ?_ ?_
  · intro a ha ha'
    have h₁ := h _ (cut_body i j ha') (cut_sub i j a)
    rw [cut_loss i j hij ha.le ha'] at h₁
    refine (abs_sub_le _ (2*M (cut i j a)) _).trans ?_
    rw [cut_loss i j hij ha.le ha',← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₂ : |M (cut i j a) - cutScale a| ≤ 9*a^3 := M_cut i j hij ha ha'
    linarith [mul_le_mul_of_nonneg_left (small_power_cut ha ha') hC.le]
  · refine log_inv_limit.inv_tendsto_atTop.congr' ?_
    filter_upwards [small_cut] with a ha
    have h := ha.1
    simp only [Pi.inv_apply,cutScale]
    field_simp

theorem deficit_cut_limit (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun a => deficit (cut i j a) / cutScale a) (𝓝[>] 0) (𝓝 2) := by
  have ht : Tendsto (fun a : ℝ => (1-a^2/4)^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((show Continuous (fun a : ℝ => (1-a^2/4)^2) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (scaled_cut_limit i j hij).div ht one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [small_cut] with a ha
  have hn : (1-a^2/4) ≠ 0 := by nlinarith [ha.1,ha.2]
  dsimp
  rw [cut_loss i j hij ha.1.le ha.2,div_right_comm,mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)]

theorem local_scale_limit :
    Tendsto (fun a : ℝ => (a^2/4)^(3/2:ℝ) * Real.log (1/(a^2/4)) / cutScale a)
      (𝓝[>] 0) (𝓝 (1/4)) := by
  have h := ((log_inv_limit.inv_tendsto_atTop.const_mul (Real.log 4)).add_const 2).div_const 8
  norm_num only [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [small_cut] with a ha
  have h₀ := ha.1
  have hp : 0 < Real.log (1/a) := Real.log_pos ((one_lt_div h₀).mpr (by linarith [ha.2]))
  have he : (a^2/4)^(3/2:ℝ) = (a/2)^3 := by
    rw [show a^2/4 = (a/2)^2 by ring,
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ a/2),
      show ((2:ℕ):ℝ)*(3/2:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hl : Real.log (1/(a^2/4)) = Real.log 4 + 2 * Real.log (1/a) := by
    rw [Real.log_div (by norm_num) (by positivity),Real.log_div (by positivity) (by norm_num),
      Real.log_pow,one_div,Real.log_inv,Real.log_one]
    push_cast
    ring
  simp only [Pi.inv_apply]
  rw [he,hl,cutScale]
  field_simp
  ring

theorem cut_first_limit (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun a => deficit (cut i j a) /
      (relativeLoss (cut i j a) ^ (3/2 : ℝ) * Real.log (1 / relativeLoss (cut i j a))))
      (𝓝[>] 0) (𝓝 8) := by
  have h := (deficit_cut_limit i j hij).div local_scale_limit (by norm_num)
  norm_num only [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [small_cut] with a ha
  have hp := cutScale_pos ha.1 ha.2
  simp only [Pi.div_apply]
  rw [cut_relative_loss i j hij ha.1.le ha.2,div_div_div_cancel_right₀ hp.ne']

theorem cut_second_limit (i j : Fin n) (hij : i ≠ j) :
    Tendsto (fun a => meanG (cut i j a) / G (cut i j a)) (𝓝[>] 0) (𝓝 2) := by
  have hG := G_cut_limit i j hij
  have h := ((deficit_cut_limit i j hij).mul cutScale_limit).div hG (by norm_num)
  have h' := (tendsto_const_nhds (x := (2:ℝ))).sub h
  norm_num at h'
  refine h'.congr' ?_
  filter_upwards [small_cut,hG.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with a ha hpos
  have hn := (cutScale_pos ha.1 ha.2).ne'
  have hp := ha.1
  have hg : G (cut i j a) ≠ 0 := by
    change 0 < G (cut i j a)/a^2 at hpos
    exact fun he => (by simp [he] at hpos)
  unfold deficit
  field_simp
  ring

end Midpoint
