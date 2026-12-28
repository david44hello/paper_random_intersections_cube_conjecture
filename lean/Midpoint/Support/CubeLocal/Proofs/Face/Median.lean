-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Midpoint.Support.CubeLocal.Proofs.Face.Base

@[expose] public section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

variable {w g : Space n → ℝ}

/-- The L¹ minimizer characterization of zero as a weighted median. -/
def Center (w g : Space n → ℝ) : Prop :=
  ∀ b : ℝ, (∫ x, w x * |g x| ∂μ n) ≤ ∫ x, w x * |g x - b| ∂μ n

theorem bounded_abs (hg : Continuous g) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ cube n, |g x| ≤ M := by
  obtain ⟨M,hM⟩ := (cube_body n).compact.bddAbove_image hg.abs.continuousOn
  exact ⟨max M 1, lt_max_of_lt_right zero_lt_one,
    fun x hx => le_max_of_le_left (hM (mem_image_of_mem _ hx))⟩

theorem center_exists (hw : Continuous w) (hn : ∀ x ∈ cube n, 0 ≤ w x) (hg : Continuous g) :
    ∃ m : ℝ, Center w (fun x => g x - m) := by
  obtain ⟨M,hM,hb⟩ := bounded_abs hg
  let J := fun m : ℝ => ∫ x, w x * |g x - m| ∂μ n
  have hJ : Continuous J := by
    unfold J
    simp_rw [μ_eq, integral_smul_measure, smul_eq_mul]
    exact continuous_const.mul (continuous_parametric_integral_of_continuous
      (f := fun (m : ℝ) x => w x * |g x - m|) (by unfold Function.uncurry; fun_prop)
        (cube_body n).compact)
  obtain ⟨m,_,hm⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
    (nonempty_Icc.mpr (by linarith)) hJ.continuousOn
  refine ⟨m, fun b => ?_⟩
  simp_rw [sub_sub]
  let r := max (-M) (min M (m+b))
  have hr : r ∈ Icc (-M) M := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine (hm hr).trans ?_
  apply mono (by fun_prop) (by fun_prop)
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hn x hx)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hb x hx)
  unfold r
  rw [abs_le]
  constructor <;> cases le_total M (m+b) with
  | inl hh => rw [min_eq_left hh, max_eq_right (by linarith)];
              linarith [le_abs_self (g x - (m+b)), neg_le_abs (g x - (m+b))]
  | inr hh => rw [min_eq_right hh]; cases le_total (-M) (m+b) with
    | inl ha => rw [max_eq_right ha]; first | exact neg_le.mp (neg_le_abs _) | exact le_abs_self _
    | inr ha => rw [max_eq_left ha]; linarith [le_abs_self (g x - (m+b)), neg_le_abs (g x - (m+b))]

theorem Center.symm_cost (h : Center w g) (hw : Continuous w) (hg : Continuous g) (b : ℝ) :
    0 ≤ ∫ x, w x * (|g x - b| - |g x|) ∂μ n := by
  simp_rw [mul_sub]
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop))]
  exact sub_nonneg.mpr (h b)

/-- A bounded nonnegative multiplier preserves a zero median. The triangle
inequality at the intermediate point c(x) g(x) gives a direct proof. -/
theorem Center.mul {c : Space n → ℝ} (h : Center w g) (hw : Continuous w)
    (hn : ∀ x ∈ cube n, 0 ≤ w x) (hg : Continuous g)
    (hc : Continuous c) (hc0 : ∀ x ∈ cube n, 0 ≤ c x) :
    Center w (fun x => c x * g x) := by
  obtain ⟨M,hM,hb⟩ := bounded_abs hc
  intro b
  apply sub_nonneg.mp
  rw [← integral_sub (int (by fun_prop)) (int (by fun_prop))]
  have h0 := mul_nonneg hM.le (h.symm_cost hw hg (b/M))
  rw [← integral_const_mul] at h0
  refine h0.trans (mono (by fun_prop) (by fun_prop) ?_)
  intro x hx
  rw [← mul_sub, mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (hn x hx)
  have hcm := sub_nonneg.mpr ((le_abs_self _).trans (hb x hx))
  have ht := abs_add_le ((M-c x)*g x) (c x * g x - b)
  rw [show (M-c x)*g x + (c x*g x-b) = M*(g x-b/M) by field_simp; ring,
    abs_mul, abs_of_pos hM, abs_mul, abs_of_nonneg hcm] at ht
  rw [abs_mul, abs_of_nonneg (hc0 x hx)]
  linarith

def signedSq (u : ℝ) := |u| * u

theorem dsignedSq (u : ℝ) : HasDerivAt signedSq (2 * |u|) u := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · convert! (hasDerivAt_abs_neg hn).mul (hasDerivAt_id' u) using 1
    simp [abs_of_neg hn]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousWithinAt (x := (0 : ℝ)) (s := {0}ᶜ)).tendsto
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp [signedSq, smul_eq_mul, ht', mul_left_comm]
  · convert! (hasDerivAt_abs_pos hp).mul (hasDerivAt_id' u) using 1
    simp [abs_of_pos hp]; ring

end Face
end CubeLocal
