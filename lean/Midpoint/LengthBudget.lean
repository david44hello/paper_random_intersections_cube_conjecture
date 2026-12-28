-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FarMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {a b δ m : ℝ} {n : ℕ} {K : Set (Space n)}

theorem penalty_near (hb : b ∈ Icc (3/4:ℝ) 1) (hm : m ∈ Icc (3/4:ℝ) 1) :
    b*remainder ((b/m)^2) ≤ 32 * (b-m)^2 := by
  have hp : 0 < m := by linarith [hm.1]
  have h : 3/4 ≤ b/m := (le_div_iff₀ hp).mpr (by linarith [hb.1,hm.2])
  have hx : 1/2 ≤ (b/m)^2 := by nlinarith
  have he : (b/m)^2-1 = (b-m)*((b+m)/m^2) := by field_simp; ring
  have h₁ : (b+m)/m^2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hb.2,hm.1,hm.2]
  have h₂ : ((b+m)/m^2)^2 ≤ 16 := by
    have hb' : 0 < b := by linarith [hb.1]
    exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (by norm_num)
  have h₃ : 0 ≤ remainder ((b/m)^2) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by linarith))
  refine (mul_le_of_le_one_left h₃ hb.2).trans ((remainder_quadratic hx).trans ?_)
  rw [he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (b-m))]

theorem penalty_shrink (hb : 0 < b) (hm : b ≤ m) (h₁ : m ≤ 1) :
    remainder ((b/m)^2) ≤ remainder (b^2) := by
  have hp := hb.trans_le hm
  have h := Real.log_le_sub_one_of_pos (pow_pos hp 2)
  have h₂ : b/m ≤ 1 := (div_le_one hp).mpr hm
  have h₃ := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (div_nonneg hb.le hp.le) h₂ (n := 2))
    (sub_nonneg.mpr (pow_le_one₀ hp.le h₁ (n := 2)))
  have he : (b/m)^2*m^2 = b^2 := by field_simp
  rw [mul_sub,mul_one,he] at h₃
  rw [remainder,remainder,div_pow,Real.log_div (by positivity) (by positivity)]
  rw [div_pow] at h₃
  linarith

theorem penalty_split (ha : a ∈ Ioc (0:ℝ) (1/4)) (hd : δ ≤ 1/4)
    (hb : b ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (1-δ) 1) :
    b*remainder ((b/m)^2) ≤ 32*longDev δ m b ^ 2 + farLog a δ b +
      (if 0 < b ∧ b < 1/2 then 2*D a else 0) := by
  have hD := D_nonneg ha.1.le (ha.2.trans (by norm_num))
  have he : 0 ≤ (if 0 < b ∧ b < 1/2 then 2*D a else 0) := by split <;> positivity
  rcases le_total (1-δ) b with h|h
  · rw [longDev,ite_eq_left h]
    exact (penalty_near ⟨by linarith,hb.2⟩ ⟨by linarith [hm.1],hm.2⟩).trans
      ((le_add_of_nonneg_right (farLog_bounds hb a δ).1).trans (le_add_of_nonneg_right he))
  rcases hb.1.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul]
    exact add_nonneg (add_nonneg (by positivity) (farLog_bounds ⟨le_rfl,zero_le_one⟩ a δ).1)
      (by split <;> positivity)
  have hh := mul_le_mul_of_nonneg_left (penalty_shrink h₀ (h.trans hm.1) hm.2) h₀.le
  rcases lt_or_ge b a with h'|h'
  · have ht := (scalar_cost hb).2.trans (mul_le_mul_of_nonneg_left
      (D_mono hb.1 h'.le (ha.2.trans (by norm_num))) (by norm_num : (0:ℝ) ≤ 2))
    rw [ite_eq_left (show 0 < b ∧ b < 1/2 from ⟨h₀,by linarith [ha.2]⟩)]
    exact (hh.trans ht).trans (le_add_of_nonneg_left
      (add_nonneg (by positivity) (farLog_bounds hb a δ).1))
  rcases h.eq_or_lt with h''|h''
  · rw [longDev,ite_eq_left h''.ge]
    exact (penalty_near ⟨by linarith,hb.2⟩ ⟨by linarith [hm.1],hm.2⟩).trans
      ((le_add_of_nonneg_right (farLog_bounds hb a δ).1).trans (le_add_of_nonneg_right he))
  rw [farLog,indicator_of_mem (show b ∈ Ico a (1-δ) from ⟨h',h''⟩)]
  exact hh.trans ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right he))

theorem penalty_test_int (hK : Inside K) (i : Fin n) :
    Integrable (fun x => B K i x * remainder ((B K i x / meanLength K i)^2)) (Face.μ n) := by
  have hi := B_unit hK i
  have hm := length_pos hK i
  simp_rw [fun x => penalty_algebra (B K i x) hm]
  exact ((((hi.natpow 3).int.div_const _).sub hi.int).sub
    (hi.log_int.const_mul _)).add (hi.int.const_mul _)

theorem penalty_total (hK : Inside K) (i : Fin n) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hd : δ ≤ 1/4) (hp : loss K ≤ δ) :
    (1-loss K)*lengthPenalty K i ≤ 32*nearVar K i δ + farPenalty K i a δ +
      512*D a*farWeight K i a δ := by
  have hm : meanLength K i ∈ Icc (1-δ) 1 :=
    ⟨(sub_le_sub_left hp _).trans (meanLength_range hK i).1,(meanLength_range hK i).2⟩
  have ht := tinyLength_meas hK i
  have hi := ((longDev_sq_unit hK i δ).int (μ := Face.μ n)).const_mul (32:ℝ)
  have hj := farLog_int hK i a δ
  have hz : Integrable ((tinyLength K i).indicator (fun _ => 2*D a)) (Face.μ n) :=
    (integrable_const _).indicator ht
  have hu : Integrable (fun x => 32*longDev δ (meanLength K i) (B K i x)^2 +
      farLog a δ (B K i x)) (Face.μ n) := hi.add hj
  rw [lengthPenalty,mul_div_cancel₀ _ (sub_pos.mpr (loss_lt_one hK.body)).ne']
  have h : (∫ x, B K i x * remainder ((B K i x / meanLength K i)^2) ∂Face.μ n) ≤
      ∫ x, 32*longDev δ (meanLength K i) (B K i x)^2 + farLog a δ (B K i x) +
        (tinyLength K i).indicator (fun _ => 2*D a) x ∂Face.μ n := by
    apply integral_mono (penalty_test_int hK i) (hu.add hz)
    intro x
    simpa only [tinyLength,indicator,mem_ofPred_eq,Pi.add_apply] using
      penalty_split ha hd (hK.range i x) hm
  rw [integral_add hu hz,integral_add hi hj,integral_const_mul,integral_indicator ht,
    setIntegral_const,smul_eq_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [mul_le_mul_of_nonneg_left (tinyLength_le hK i (hp.trans hd) ha.2 hd)
    (D_nonneg ha.1.le (ha.2.trans (by norm_num)))]

theorem variance_total (hK : Inside K) (i : Fin n) (ha : a ≤ 1/4) (hd : δ ≤ 1/4)
    (hp : loss K ≤ 1/4) :
    (1-loss K)*variance (uniform K) (B K i) ≤ nearVar K i δ + 264*farWeight K i a δ := by
  have ht := shortSide_meas hK i δ
  have hB := (B_unit hK i).mul (lengthError_unit hK i)
  have hi := (longDev_sq_unit hK i δ).int (μ := Face.μ n)
  have hj := (integrable_const (μ := Face.μ n) (1:ℝ)).indicator ht
  have h : (∫ x, B K i x * lengthError K i x ∂Face.μ n) ≤
      ∫ x, longDev δ (meanLength K i) (B K i x)^2 +
        (shortSide K i δ).indicator (fun _ => (1:ℝ)) x ∂Face.μ n := by
    refine integral_mono hB.int (hi.add hj) ?_
    intro x
    change B K i x * lengthError K i x ≤ longDev δ (meanLength K i) (B K i x)^2 +
      (shortSide K i δ).indicator (fun _ => (1:ℝ)) x
    by_cases he : 1-δ ≤ B K i x
    · rw [longDev,ite_eq_left he]
      exact (mul_le_of_le_one_left (lengthError_unit hK i |>.lo x) (hK.range i x).2).trans
        (le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _))
    rcases (hK.range i x).1.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
      exact add_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [indicator_of_mem (show x ∈ shortSide K i δ from ⟨hz,lt_of_not_ge he⟩)]
    exact (hB.hi x).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [integral_add hi hj,integral_indicator ht,setIntegral_const,smul_eq_mul,mul_one] at h
  rw [← lengthError_mean hK,mul_div_cancel₀ _ (sub_pos.mpr (loss_lt_one hK.body)).ne']
  exact h.trans (add_le_add le_rfl (shortSide_le hK i hp ha hd))

end Midpoint
