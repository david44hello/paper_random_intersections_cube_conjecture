-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Smooth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open scoped NNReal Convolution
open ContinuousLinearMap
variable {f : Space n → ℝ} {K : ℝ≥0}

/-- Convex McShane extension, attained because the cube is compact. -/
theorem extend (hc : ConvexOn ℝ (cube n) f) (hl : LipschitzOnWith K f (cube n)) :
    ∃ g : Space n → ℝ, ConvexOn ℝ univ g ∧ LipschitzWith K g ∧ EqOn g f (cube n) := by
  let F := fun x y => f y + (K : ℝ) * ‖x - y‖
  have hex (x : Space n) : ∃ y ∈ cube n, IsMinOn (F x) (cube n) y :=
    (cube_body n).compact.exists_isMinOn
      ((cube_body n).interiorNonempty.mono interior_subset)
      (hl.continuousOn.add (by fun_prop))
  choose y hy hm using hex
  let g := fun x => F x (y x)
  have hmin (x z : Space n) (hz : z ∈ cube n) : g x ≤ F x z := hm x hz
  refine ⟨g, ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ z _ a b ha hb hab
    have hc' := hc.2 (hy x) (hy z) ha hb hab
    refine (hmin _ _ ((cube_body n).convex (hy x) (hy z) ha hb hab)).trans ?_
    have hn := norm_add_le (a • (x - y x)) (b • (z - y z))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hn
    simp only [g,F,smul_eq_mul] at hc' ⊢
    rw [show a • x + b • z - (a • y x + b • y z) =
      a • (x - y x) + b • (z - y z) by module]
    linarith [mul_le_mul_of_nonneg_left hn K.coe_nonneg]
  · have one (x z : Space n) : g x - g z ≤ K * dist x z := by
      have hb := hmin x (y z) (hy z)
      have hh := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub x z (y z))
        K.coe_nonneg
      rw [dist_eq_norm]
      unfold g F at *
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [one x z, dist_comm x z ▸ one z x], one x z⟩
  · intro x hx
    refine le_antisymm (by simpa [F] using hmin x x hx) ?_
    have hi := hl.dist_le_mul x hx (y x) (hy x)
    rw [Real.dist_eq, dist_eq_norm] at hi
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hi))

/-- Convolution preserves convexity. The uniform approximation bound suffices
because gradient components are trapped between secants. -/
theorem mollify (hc : ConvexOn ℝ univ f) (hl : LipschitzWith K f)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : Space n → ℝ, Smooth g ∧ ∀ x, |g x - f x| ≤ η := by
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp hl.uniformContinuous η hη
  let φ : ContDiffBump (0 : Space n) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let g : Space n → ℝ := φ.normed volume ⋆[lsmul ℝ ℝ, volume] f
  have hli := hl.continuous.locallyIntegrable (μ := volume)
  have hg (x : Space n) : Integrable (fun t => φ.normed volume t * f (x-t)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hli x
  refine ⟨g, ⟨φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hli,
    convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    change (∫ t, φ.normed volume t * f (a • x + b • y - t)) ≤
      a * (∫ t, φ.normed volume t * f (x-t)) + b * (∫ t, φ.normed volume t * f (y-t))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hg x).const_mul _) ((hg y).const_mul _)]
    refine integral_mono (hg _) (((hg x).const_mul _).add ((hg y).const_mul _)) fun t => ?_
    have hv := hc.2 (mem_univ (x-t)) (mem_univ (y-t)) ha hb hab
    rw [show a • (x-t) + b • (y-t) = a • x + b • y - t by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]] at hv
    simp only [smul_eq_mul] at hv
    dsimp only
    linarith [mul_le_mul_of_nonneg_left hv (φ.nonneg_normed (μ := volume) t)]
  · intro x
    rw [← Real.dist_eq]
    exact φ.dist_normed_convolution_le hl.continuous.aestronglyMeasurable fun y hy =>
      (hr' (Metric.mem_ball.mp hy)).le

end Face
end CubeLocal
