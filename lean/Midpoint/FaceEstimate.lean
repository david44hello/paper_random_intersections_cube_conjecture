-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SmoothFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology NNReal
namespace Midpoint

variable {n : ℕ} {f : Space n → ℝ}

theorem smooth_shift (h : Face.Smooth f) (a : ℝ) : Face.Smooth (fun x => f x + a) := by
  refine ⟨h.c2.add contDiff_const, convex_univ, ?_⟩
  intro x hx y hy r s hr hs he
  have h := h.cv.2 hx hy hr hs he
  simp only [smul_eq_mul] at h ⊢
  linarith [congrArg (fun z => z*a) he]

theorem smooth_sequence (hc : ConvexOn ℝ (cube n) f) {C : ℝ≥0}
    (hl : LipschitzOnWith C f (cube n)) (hf : ∀ x ∈ cube n, 0 ≤ f x) :
    ∃ F : ℕ → Space n → ℝ, (∀ j, Face.Smooth (F j)) ∧
      (∀ j x, x ∈ cube n → 0 ≤ F j x) ∧
      (∀ x ∈ cube n, Tendsto (fun j => F j x) atTop (𝓝 (f x))) ∧
      (∀ j x, x ∈ cube n → |F j x| ≤ |f x| + 2) := by
  obtain ⟨g,hg,hg',he⟩ := Face.extend hc hl
  let a := fun j : ℕ => 1/((j:ℝ)+1)
  choose G hG hdist using fun j => Face.mollify hg hg' (show 0 < a j by unfold a; positivity)
  have h (j : ℕ) (x) (hx : x ∈ cube n) : |G j x - f x| ≤ a j := he hx ▸ hdist j x
  refine ⟨fun j x => G j x + a j,fun j => smooth_shift (hG j) _,?_,?_,?_⟩
  · intro j x hx
    linarith [(abs_le.mp (h j x hx)).1,hf x hx]
  · intro x hx
    have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun j => G j x) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
        (fun j => by rw [Real.dist_eq]; exact h j x hx) ht)
    simpa using hlim.add ht
  · intro j x hx
    have ha : a j ≤ 1 := (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)
    rw [abs_of_nonneg (by linarith [(abs_le.mp (h j x hx)).1,hf x hx] : 0 ≤ G j x + a j)]
    linarith [(abs_le.mp (h j x hx)).2,le_abs_self (f x)]

theorem face_limit {F : ℕ → Space n → ℝ} (hF : ∀ j, Face.Smooth (F j))
    (hlim : ∀ x ∈ cube n, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hb : ∀ j x, x ∈ cube n → |F j x| ≤ |f x| + 2)
    (hf : ContinuousOn f (cube n)) {w : Space n → ℝ} (hw : Continuous w) :
    Tendsto (fun j => ∫ x, F j x * w x ∂Face.μ n) atTop
      (𝓝 (∫ x, f x * w x ∂Face.μ n)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => (|f x| + 2) * |w x|)
  · exact fun j => ((hF j).cont.mul hw).aestronglyMeasurable
  · rw [Face.μ_eq]
    exact (((hf.abs.add continuousOn_const).mul hw.abs.continuousOn).integrableOn_compact
      (μ := volume) (cube_body n).compact).smul_measure (by finiteness)
  · intro j
    filter_upwards [Face.ae_cube n] with x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (hb j x hx) (abs_nonneg _)
  · filter_upwards [Face.ae_cube n] with x hx
    exact (hlim x hx).mul_const _

/-- Lemma 5.1. The integral is over the uniform probability on the whole cube.
The constant 3/(10(4h+2)) depends only on the face dimension h. -/
theorem face_estimate : FaceEstimate := by
  intro n hn
  have hfac : 0 < factor n + 1 := by unfold factor; positivity
  refine ⟨(3/10)/(factor n+1),by positivity,?_⟩
  rintro f hc ⟨C,hl⟩ hf hz
  obtain ⟨F,hF,hp,hlim,hb⟩ := smooth_sequence hc hl hf
  have hw : Continuous (fun x : Space n => ∑ i, W (x i)) :=
    continuous_finsetSum _ fun i _ => weight_continuous.comp (continuous_apply i)
  have hd : Continuous (fun x : Space n => D (faceDistance x)) := D_cont.comp faceDistance_cont
  have hw' := (face_limit hF hlim hb hl.continuousOn hw).const_mul (factor n+1)
  have hd' := ((face_limit hF hlim hb hl.continuousOn hd).sub
    ((hlim 0 (cube_mem.mpr (by simp))).const_mul (factor n))).const_mul (3/10)
  have h := le_of_tendsto_of_tendsto' hd' hw' (fun j => smooth_face hn (hF j) (hp j))
  rw [hz,mul_zero,sub_zero] at h
  rw [uniform_cube_eq,div_mul_eq_mul_div,div_le_iff₀ hfac,mul_comm _ (factor n+1)]
  simpa only [D_eq, mul_assoc] using h

end Midpoint
