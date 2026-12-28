-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseExpansion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] {E : EventList n ι}

def EventList.localSum (E : EventList n ι) (g : ℝ → ℝ) (e : ι) :=
  ∑ i ∈ E.site e, ∫ x in E.fail e, g (x i) ∂Face.μ n

theorem coord_centered {g : ℝ → ℝ} (hg : Continuous g) (hg₀ : (∫ t, g t ∂Face.marginal) = 0)
    (n : ℕ) : (∫ x : Space n, ∑ i, g (x i) ∂Face.μ n) = 0 := by
  have hi (i : Fin n) : Integrable (fun x : Space n => g (x i)) (Face.μ n) :=
    Face.int (hg.comp (continuous_apply i))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [fun i => eval_integral i hg.measurable,hg₀]
  simp

theorem W_marginal : (∫ t, W t ∂Face.marginal) = 0 := by
  rw [Face.marginal,integral_smul_measure,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),weight_mean_zero,smul_zero]

theorem W_twenty {t : ℝ} (ht : |t| ≤ 1) : |W t| ≤ 20 := by
  have h := W_tangent (x := 1) (by norm_num) (abs_nonneg t) ht
  rw [mul_one,W_abs,show W 1 = 0 by norm_num [W]] at h
  exact abs_le.mpr ⟨by linarith [abs_nonneg t],by linarith [W_bound ht]⟩

theorem moment_twenty {t : ℝ} (ht : |t| ≤ 1) : |momentTerm t| ≤ 20 := by
  rw [momentTerm,abs_le]
  have h := (sq_le_one_iff_abs_le_one _).mpr ht
  constructor <;> nlinarith

theorem EventList.whole_hole (E : EventList n ι) (hK : Body E.body) {f : Density n}
    (hi : Integrable f (Face.μ n)) (hz : (∫ x, f x ∂Face.μ n) = 0) :
    -(∫ x in E.whole, f x ∂Face.μ n) = ∫ x in cube n \ E.body, f x ∂Face.μ n := by
  have he : E.body =ᵐ[Face.μ n] E.whole := by
    filter_upwards [Face.ae_cube n] with x hx; simp [EventList.body,hx]
  rw [setIntegral_sdiff hK.compact.measurableSet hi.integrableOn E.body_sub,
    Measure.restrict_eq_self_of_ae_mem (Face.ae_cube n),Measure.restrict_congr_set he,hz,zero_sub]

theorem EventList.moment_identity (E : EventList n ι) (hK : Body E.body) :
    -(∫ x in E.whole, ∑ i, momentTerm (x i) ∂Face.μ n) =
    firstOrder E.body + 2*loss E.body := by
  have ht (x : Space n) : (∑ i, momentTerm (x i)) = score x + 2 := by
    simp [score,momentTerm,sqNorm,Finset.sum_sub_distrib,← Finset.mul_sum]; ring
  have hi : Integrable (fun x : Space n => ∑ i, momentTerm (x i)) (Face.μ n) :=
    Face.int (by fun_prop)
  rw [E.whole_hole hK hi (coord_centered momentTerm_cont momentTerm_avg n)]
  simp_rw [ht]
  rw [integral_add (Face.int score_cont).integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mass_hole hK E.body_sub,firstOrder]
  ring

theorem EventList.direct_lower (E : EventList n ι) (hK : Body E.body) :
    -(∫ x in E.whole, ∑ i, momentTerm (x i) ∂Face.μ n)/E.mass Finset.univ +
      2*Real.log (E.mass Finset.univ) ≤ G E.body := by
  have hd := sub_pos.mpr (loss_lt_one hK)
  have hp : 0 < (Face.μ n).real E.body := by rwa [mass_loss hK E.body_sub]
  rw [E.moment_identity hK,E.same_mass hK]
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [mul_add,mul_div_cancel₀ _ hd.ne']
  linarith only [weighted_identity hK E.body_sub,mul_nonneg hd.le (delta_nonneg (event_pos hp))]

variable [DecidableEq ι]

def EventList.localError (E : EventList n ι) (k b : ℕ) :=
  20*k*(2*(∑ e, E.pairCost e) + 4*((k*b:ℕ):ℝ)*(∑ e, E.prob e ^ 2))

theorem SparseRegime.leading (h : SparseRegime E k b) {g : ℝ → ℝ} (hg : Continuous g)
    (hz : (∫ t, g t ∂Face.marginal) = 0) (hb : ∀ {t}, |t| ≤ 1 → |g t| ≤ 20) :
    (∑ e, E.localSum g e) - E.localError k b ≤
      -(∫ x in E.whole, ∑ i, g (x i) ∂Face.μ n)/E.mass Finset.univ := by
  apply h.centered_sum (F := fun i x => g (x i)) (by norm_num)
    (fun i => hg.measurable.comp (measurable_pi_apply i))
  · exact fun i x y he => congrArg g (he i (Finset.mem_singleton_self i))
  · intro i; rw [eval_integral i hg.measurable,hz]
  exact fun i => (Face.ae_cube n).mono fun x hx => hb (cube_mem.mp hx i)

def sparseConstant (k b : ℕ) : ℝ :=
  1 + 40*k*(2+4*((k*b:ℕ):ℝ)) + 2*(4+4*((k*b:ℕ):ℝ)) + 128*b*k +
    48000808 * momentConstant k b

def EventList.lossCost (E : EventList n ι) :=
  (∑ e, E.pairCost e) + ∑ e, E.prob e ^ (3/2:ℝ)

theorem sparseConstant_pos (k b : ℕ) : 0 < sparseConstant k b := by
  have := momentConstant_nonneg k b
  unfold sparseConstant
  positivity

theorem general_cost (E : EventList n ι) (k b : ℕ) :
    2 * E.localError k b +
      (2*(4+4*((k*b:ℕ):ℝ)) + 128*b*k) * (∑ e, E.prob e ^ 2) +
      48000808 * (momentConstant k b * ∑ e, E.prob e ^ (3/2:ℝ)) ≤
      sparseConstant k b * E.lossCost := by
  have h₀ : 0 ≤ ∑ e, E.pairCost e := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h₁ : 0 ≤ ∑ e, E.prob e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : (∑ e, E.prob e ^ 2) ≤ ∑ e, E.prob e ^ (3/2:ℝ) := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (E.prob_nonneg e) measureReal_le_one
      (by norm_num) (by norm_num)
  have h₃ := momentConstant_nonneg k b
  let d : ℝ := ((k*b:ℕ):ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 0 ≤ (2*(4+4*d)+128*b*k + 40*k*(4*d)) *
      ((∑ e, E.prob e ^ (3/2:ℝ)) - ∑ e, E.prob e ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h₂)
  have ht : 0 ≤ 40*k*(4*d)*(∑ e, E.pairCost e) +
      (1 + 2*(4+4*d) + 128*b*k + 48000808*momentConstant k b)*(∑ e, E.pairCost e) +
      (1+40*k*2)*(∑ e, E.prob e^(3/2:ℝ)) := by
    have := h₁.trans h₂
    positivity
  unfold EventList.localError sparseConstant EventList.lossCost
  unfold d at he ht
  linarith only [he,ht]

theorem SparseRegime.direct_event_bound (h : SparseRegime E k b) (hK : Body E.body) :
    (∑ e, (E.localSum momentTerm e - 2*E.prob e)) - sparseConstant k b*E.lossCost ≤ G E.body := by
  have h₁ := h.leading momentTerm_cont momentTerm_avg moment_twenty
  have h₂ := E.direct_lower hK
  have h₃ : 0 ≤ E.localError k b := by
    have : 0 ≤ ∑ e, E.pairCost e := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
    unfold EventList.localError
    positivity
  have h₄ : 0 ≤ 128*b*k*(∑ e, E.prob e^2) := by positivity
  have h₅ : 0 ≤ momentConstant k b * ∑ e, E.prob e^(3/2:ℝ) :=
    mul_nonneg (momentConstant_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (E.prob_nonneg _) _)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  linarith only [h₁,h₂,h₃,h₄,h₅,general_cost E k b,h.log_bound]

theorem SparseRegime.deficit_event_bound (h : SparseRegime E k b) (hn : 0 < n)
    (hK : Body E.body) :
    2*(∑ e, E.localSum W e) - sparseConstant k b*E.lossCost ≤ deficit E.body := by
  have h₁ := h.leading weight_continuous W_marginal W_twenty
  have he : -(∫ x in E.whole, ∑ i, W (x i) ∂Face.μ n) = M E.body := by
    rw [E.whole_hole (f := fun x => ∑ i, W (x i)) hK (Face.int totalWeight_cont) (coord_centered weight_continuous W_marginal n),
      M,uniform_cube_eq]
  rw [he] at h₁
  have h₂ := h.deficit_estimate hn hK
  rw [mul_div_assoc] at h₂
  have h₃ : 0 ≤ 2*(4+4*((k*b:ℕ):ℝ))*(∑ e, E.prob e^2) := by positivity
  linarith only [h₁,h₂,h₃,general_cost E k b,sparse_moment_sum h]

end Midpoint
