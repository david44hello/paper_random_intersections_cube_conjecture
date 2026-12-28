-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Identities

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open scoped NNReal
variable {m n : ℕ} {K : Set (Space (m+1))} {δ C t : ℝ}

/-- A symmetric body contains a neighborhood of the origin. -/
theorem origin_interior {S : Set (Space n)} (hS : Body S) : (0 : Space n) ∈ interior S := by
  obtain ⟨x,hx⟩ := hS.interiorNonempty
  have hcont : Continuous (fun y : Space n => (2:ℝ) • y + x) := by fun_prop
  have ht : ∀ᶠ y : Space n in 𝓝 0, (2:ℝ) • y + x ∈ S :=
    hcont.continuousAt (x := 0) (mem_interior_iff_mem_nhds.mp (by simpa using hx))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ht] with y hy
  have hc := hS.convex hy (hS.symm _ (interior_subset hx))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rwa [show (1/2:ℝ) • ((2:ℝ) • y + x) + (1/2:ℝ) • -x = y by module] at hc

theorem body_identities (hK : Body K) : RadialIdentities K (profile K) :=
  radialIdentities hK (origin_interior hK)

theorem theta_lipschitz (i : Fin (m+1)) : LipschitzWith 1 (theta i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp [theta, dist_nonneg]
  · simpa [theta] using dist_le_pi_dist x y l

theorem profile_lipschitz (hK : Body K) (i : Fin (m+1)) :
    ∃ k : ℝ≥0, LipschitzWith k (profile K i) := by
  obtain ⟨k,hk⟩ := hK.convex.lipschitz_gauge (mem_interior_iff_mem_nhds.mp (origin_interior hK))
  refine ⟨k * 1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  unfold profile
  rw [dist_sub_right]
  exact (hk.comp (theta_lipschitz i)).dist_le_mul x y

theorem profile_convex (hK : Body K) (i : Fin (m+1)) :
    ConvexOn ℝ univ (profile K i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have he : theta i (a • x + b • y) = a • theta i x + b • theta i y := by
    ext j
    refine i.succAboveCases ?_ (fun l => ?_) j <;> simp [theta, hab]
  have hga := gauge_add_le hK.convex
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp (origin_interior hK)))
    (a • theta i x) (b • theta i y)
  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at hga
  change gauge K (theta i (a • x + b • y)) - 1 ≤
    a * (gauge K (theta i x) - 1) + b * (gauge K (theta i y) - 1)
  rw [he]
  linarith only [hab,hga]

theorem gauge_pullback (A : Frame n) (S : Set (Space n)) (x : Space n) :
    gauge (A.symm '' S) x = gauge S (A x) := by
  rw [A.image_symm_eq_preimage, gauge_def', gauge_def']
  simp only [mem_preimage, map_smul]

/-- The face error in the original coordinates of Proposition 2.1. -/
def fitted (K : Set (Space (m+1))) (A : Frame (m+1)) (i : Fin (m+1)) (z : Space m) : ℝ :=
  gauge K (A (i.insertNth (1:ℝ) z)) - 1

theorem profile_pullback (A : Frame (m+1)) :
    profile (A.symm '' K) = fitted K A := by
  funext i z
  exact congrArg (fun r => r-1) (gauge_pullback A K (theta i z))

theorem fitted_identities (hK : Body K) (A : Frame (m+1)) :
    RadialIdentities (A.symm '' K) (fitted K A) := by
  rw [← profile_pullback]
  exact body_identities (hK.frame _)

/-- Signed lower bound in terms of the mean face curvature and the
volume estimate, for any specified frame satisfying the face bounds. -/
theorem fitted_comparison (hK : Body K) (A : Frame (m+1))
    (h : Small (m+1) δ) (hC : 0 < C)
    (hb : ∀ i z, z ∈ cube m → |fitted K A i z| ≤ δ)
    (hw : ∀ i, Weights δ C (fitted K A i)) :
    ((m+1:ℕ):ℝ) * avg (fun i => L (fitted K A i)) / 8 ≤ gap (unif K) ∧
    vol (K ∆ (A '' cube (m+1))) / vol (A '' cube (m+1)) ≤ 16*C * gap (unif K) := by
  apply comparison_image hK A h hC _ (fitted_identities hK A)
  intro i
  refine ⟨?_, ?_, hb i, hw i⟩
  · rw [← profile_pullback]
    exact profile_convex (hK.frame _) _
  · rw [← profile_pullback]
    exact profile_lipschitz (hK.frame _) _

/-- The §4 conclusion of Proposition 2.1 for the fitted body. Its
remaining inputs are the uniform face error from Lemma 2.2 and the three
centered bounds from §3. The comparison constant is 16 times the
constant in the absolute first moment estimate. -/
theorem fitted_body (hK : Body K) (A : Frame (m+1))
    (hn : 2 ≤ m+1) (ht : 0 ≤ t) (hr : t ≤ radius (m+1)) (hC : 0 < C)
    (hb : ∀ (i : Fin (m+1)) (z : Space m), z ∈ cube m → |gauge K (A (i.insertNth (1:ℝ) z)) - 1| ≤ 34*t)
    (hw : ∀ i : Fin (m+1), Weights (68*t) C (fun z : Space m => gauge K (A (i.insertNth (1:ℝ) z)) - 1)) :
    0 ≤ gap (unif K) ∧
    vol (K ∆ (A '' cube (m+1))) / vol (A '' cube (m+1)) ≤ 16*C * gap (unif K) := by
  have hsmall := small_of_radius hn ht hr
  have hbound (i : Fin (m+1)) (z : Space m) (hz : z ∈ cube m) : |fitted K A i z| ≤ 68*t :=
    (hb i z hz).trans (by linarith)
  obtain ⟨hg, hv⟩ := fitted_comparison hK A hsmall hC hbound hw
  have hL : 0 ≤ avg (fun i => L (fitted K A i)) :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hw i).nonneg hC) (Nat.cast_nonneg _)
  exact ⟨le_trans (by positivity) hg, hv⟩

end RadialGap
end CubeLocal
