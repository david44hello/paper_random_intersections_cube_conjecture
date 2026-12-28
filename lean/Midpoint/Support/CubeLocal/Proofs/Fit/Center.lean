-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Bounds
public import Midpoint.Support.CubeLocal.Proofs.Fit.Parts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open scoped NNReal
variable {S : Set (Space (m+1))} {B : Mat (m+1)}

def form (v : Space m) : Space m →L[ℝ] ℝ :=
  (show Space m →ₗ[ℝ] ℝ from
    { toFun := fun z => ∑ j, v j * z j
      map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }).toContinuousLinearMap

def bias (a : ℝ) (v : Space m) (x : Space m) := a + form v x

theorem bias_grad (a : ℝ) (v x : Space m) (i : Fin m) :
    Face.grad (bias a v) x i = v i := by
  have hd : HasFDerivAt (bias a v) (form v) x :=
    (form v).hasFDerivAt.const_add a
  rw [Face.grad, hd.fderiv]
  change (∑ j, v j * (Pi.single i (1 : ℝ) : Space m) j) = v i
  simp [Pi.single_apply]

theorem bias_mean (a : ℝ) (v : Space m) : mean (bias a v) = a := by
  have hi := Face.int (form v).continuous
  unfold mean bias
  rw [integral_add (integrable_const _) hi]
  have hz : (∫ x, form v x ∂Face.μ m) = 0 := by
    change (∫ x, ∑ j, v j * x j ∂Face.μ m) = 0
    rw [integral_finsetSum _ fun j _ => Face.int (by fun_prop)]
    simp [integral_const_mul, Face.coord_mean]
  simp [hz]

theorem bias_beta (a : ℝ) (v : Space m) (i : Fin m) :
    Face.β (bias a v) i = v i := by
  simp only [Face.β, bias_grad, integral_mul_const, Face.W_mean]
  ring

theorem bias_shift {f : Density m} {k : ℝ≥0} (hf : LipschitzWith k f)
    (a : ℝ) (v : Space m) (i : Fin m) :
    Face.β (fun x => f x + bias a v x) i = slope f i + v i := by
  have hl : LipschitzWith ‖form v‖₊ (bias a v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [bias, bias, dist_add_left]
    exact (form v).lipschitzWith.dist_le_mul _ _
  have hs := slope_eq_beta (hf.add hl) i
  rw [← hs, ← bias_beta a v i, ← slope_eq_beta hl i]
  have hc : Continuous f := hf.continuous
  have hb := hl.continuous
  simp only [slope, mean, mul_add]
  have hw := (continuous_apply i : Continuous fun z : Space m => z i).mul (Face.cont_W i)
  have hf' : Integrable (fun z => z i * Face.W z i * f z) (Face.μ m) := Face.int (hw.mul hc)
  have hb' : Integrable (fun z => z i * Face.W z i * bias a v z) (Face.μ m) :=
    Face.int (hw.mul hb)
  rw [integral_add hf' hb', mul_add]

def offRow (B : Mat (m+1)) (i : Fin (m+1)) : Space m := fun j => B i (i.succAbove j)

theorem face_split (S : Set (Space (m+1))) (B : Mat (m+1)) (i : Fin (m+1)) :
    posFace S B i = fun x => remainder S B i x + bias (B i i) (offRow B i) x := by
  ext z
  have he : B.mulVec (theta i z) i = bias (B i i) (offRow B i) z := by
    change (∑ j, B i j * theta i z j) = B i i + ∑ j, B i (i.succAbove j) * z j
    rw [Fin.sum_univ_succAbove _ i]
    simp [theta]
  unfold posFace remainder
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, he, show theta i z i = 1 by simp [theta]]
  ring

theorem centered_fixed (hk : Body S) (ht : 0 ≤ t) (h : sandwiched S t)
    (hfixed : update S B = B) (i : Fin (m+1)) : centered (posFace S B i) := by
  obtain ⟨_, hl⟩ := rem_lipschitz hk ht h B i
  have hd : -mean (remainder S B i) = B i i := by
    simpa [update] using congrArg (fun M : Mat (m+1) => M i i) hfixed
  rw [face_split]
  constructor
  · have hc : Continuous (bias (B i i) (offRow B i)) :=
      continuous_const.add (form _).continuous
    unfold mean
    rw [integral_add (Face.int hl.continuous) (Face.int hc)]
    change mean (remainder S B i) + mean (bias _ _) = 0
    rw [bias_mean, ← hd, add_neg_cancel]
  · intro j
    have ho : -slope (remainder S B i) j = offRow B i j := by
      simpa [update, offRow] using
        congrArg (fun M : Mat (m+1) => M i (i.succAbove j)) hfixed
    rw [bias_shift hl, ← ho, add_neg_cancel]

theorem normalization (hk : Body S) (ht : 0 < t) (hu : t ≤ radius (m+1)) (h : sandwiched S t)
    (hs : ∀ B ∈ domain S t, smallRows t (update S B))
    (he : ∀ B ∈ domain S t, respects S (update S B)) :
    ∃ A : Frame (m+1), normalized S A t := by
  have hsmall := (radius_bound hu).2
  obtain ⟨_, hLip⟩ := hk.convex.lipschitz_gauge (nhds ht.le h)
  obtain ⟨B, hB, hfix⟩ := fixed ht.le hLip.continuous hs he
  obtain ⟨A, hA, hc, hs'⟩ := make_frame ht.le (by linarith) hB
  refine ⟨A, hc, hs', fun i => ?_⟩
  simp only [hA]
  refine ⟨centered_fixed hk ht.le h hfix i, fun z hz => ?_⟩
  obtain ⟨hl, hm, hh⟩ := gauge_theta_bounds ht.le hu h hB.1 i hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Fit
end CubeLocal
