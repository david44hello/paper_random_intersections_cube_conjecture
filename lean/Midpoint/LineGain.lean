-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FaceWeights

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.Face (Smooth grad ray e along ray_mem ray_i sub_le_int)
open scoped Topology
namespace Midpoint
variable {n : ℕ} {f : Density n} {x : Space n} {i : Fin n}

theorem ray_norm (hi : x i = 0) (t : ℝ) :
    ‖ray x (e i) t‖ = max ‖x‖ |t| := by
  have hle : 0 ≤ max ‖x‖ |t| := (norm_nonneg _).trans (le_max_left _ _)
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hle]
    intro j
    by_cases hj : j = i
    · subst j
      rw [ray_i hi, Real.norm_eq_abs]
      exact le_max_right _ _
    · simpa [ray,e,hj] using (norm_le_pi_norm x j).trans (le_max_left ‖x‖ |t|)
  · apply max_le
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      by_cases hj : j = i
      · subst j
        rw [hi,norm_zero]
        exact norm_nonneg _
      · simpa [ray,e,hj] using norm_le_pi_norm (ray x (e i) t) j
    · simpa only [ray_i hi,Real.norm_eq_abs] using norm_le_pi_norm (ray x (e i) t) i

theorem ray_cont (x d : Space n) : Continuous (ray x d) := by unfold ray; fun_prop

theorem ray_grad_mono (hf : Smooth f) (x : Space n) (i : Fin n) :
    Monotone (fun t => grad f (ray x (e i) t) i) := by
  have h (t : ℝ) : HasDerivAt (fun u => f (ray x (e i) u)) (grad f (ray x (e i) t) i) t :=
    along (hf.diff _)
  intro a b hab
  dsimp only
  rw [← (h a).deriv, ← (h b).deriv]
  exact (hf.convex_ray x (e i)).monotoneOn_deriv (fun t _ => (h t).differentiableAt)
    (mem_univ _) (mem_univ _) hab

theorem integrate_pair {F : ℝ → ℝ} (hc : Continuous F)
    (h : 0 ≤ ∫ t in (0:ℝ)..1, F t + F (-t)) : 0 ≤ ∫ t in (-1:ℝ)..1, F t := by
  have hneg : Continuous (fun t : ℝ => F (-t)) := hc.comp continuous_neg
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hneg.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)] at h
  exact h

/-- Pair opposite points on each coordinate line before comparing the
primitive to a smaller even weight. -/
theorem line_gain (hf : Smooth f) (i : Fin n) {w : Density n} (hw : Continuous w)
    (he : ∀ x : Space n, x i = 0 → ∀ t, w (ray x (e i) (-t)) = w (ray x (e i) t))
    (hle : ∀ y ∈ cube n, w y ≤ Q (distCoord y i)) :
    0 ≤ ∫ y, (f y * W (y i) - 3/10 * w y * (y i) * grad f y i) ∂Face.μ n := by
  let F (y : Space n) := f y * W (y i) - 3/10 * w y * (y i) * grad f y i
  have hc : Continuous F := (hf.cont.mul (weight_continuous.comp (continuous_apply i))).sub
    (((continuous_const.mul hw).mul (continuous_apply i)).mul (hf.cgrad i))
  apply Face.slice i hc
  intro x hx hi
  let z := ray x (e i)
  have hz := ray_cont x (e i)
  have hz' : Continuous z := hz
  apply integrate_pair (hc.comp hz')
  let P (t : ℝ) := -(3*U t)*(f (z t)+f (z (-t)))
  have hp : Continuous P := (continuous_const.mul U_continuous).neg.mul
    ((hf.cont.comp hz').add (hf.cont.comp (hz'.comp continuous_neg)))
  have hG : Continuous (fun t => F (z t) + F (z (-t))) :=
    (hc.comp hz').add (hc.comp (hz'.comp continuous_neg))
  have h : P 1 - P 0 ≤ ∫ t in (0:ℝ)..1, F (z t) + F (z (-t)) := by
    refine sub_le_int hp hG ∅ zero_le_one ?_
    intro t ht _
    have h₁ : HasDerivAt (fun u => f (z u)) (grad f (z t) i) t := along (hf.diff _)
    have h₂ : HasDerivAt (fun u => f (z u)) (grad f (z (-t)) i) (-t) := along (hf.diff _)
    have hneg : HasDerivAt (fun u => f (z (-u))) (-(grad f (z (-t)) i)) t := by
      simpa [Function.comp_def] using h₂.comp t (hasDerivAt_id' t).neg
    refine ⟨_, (primitive_derivative (by linarith [ht.1] : -1 < t) ht.2).mul (h₁.add hneg),?_⟩
    have hgrad : grad f (z (-t)) i ≤ grad f (z t) i :=
      ray_grad_mono hf x i (neg_le_self ht.1.le)
    have hweight := hle (z t) (ray_mem hx hi ⟨by linarith [ht.1],ht.2.le⟩)
    have he₁ : z t i = t := ray_i hi t
    have he₂ : z (-t) i = -t := ray_i hi (-t)
    rw [distCoord, he₁, abs_of_pos ht.1, Q_eq] at hweight
    have hprim : 3/10 * w (z t) * t ≤ 3 * U t := by
      linarith [mul_le_mul_of_nonneg_right hweight ht.1.le, U_coercive ht.1.le ht.2.le]
    have hw' : w (z (-t)) = w (z t) := he x hi t
    simp only [F, he₁, he₂, weight_even, hw']
    linarith only [mul_le_mul_of_nonneg_right hprim (sub_nonneg.mpr hgrad)]
  have hp₀ : U 0 = 0 := by simp [U]
  have hp₁ : U 1 = 0 := by norm_num [U]
  simp only [P,hp₀,hp₁,mul_zero, neg_zero, zero_mul,sub_zero] at h
  exact h

theorem common_gain (hf : Smooth f) (i : Fin n) :
    0 ≤ ∫ y, (f y * W (y i) - 3/10 * common y * (y i) * grad f y i) ∂Face.μ n := by
  apply line_gain hf i common_cont _ (fun y hy => common_le hy i)
  intro x hx t
  simp only [common, faceDistance, ray_norm hx, abs_neg]

theorem capped_gain (hf : Smooth f) (i : Fin n) :
    0 ≤ ∫ y, (f y * W (y i) - 3/10 * capped i y * (y i) * grad f y i) ∂Face.μ n := by
  apply line_gain hf i (capped_cont i) _ (fun y hy => capped_le hy i)
  intro x hx t
  simp only [capped, faceDistance, distCoord, ray_norm hx, ray_i hx, abs_neg]

end Midpoint
