-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Row
public import Midpoint.Support.CubeLocal.Proofs.Equivariance
public import Midpoint.Support.CubeLocal.Proofs.Face
public import Midpoint.Support.CubeLocal.Proofs.RadialGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

open scoped NNReal

theorem mean_eq (f : Density m) : mean f = RadialGap.E f := by
  rw [mean, Face.μ_eq, integral_smul_measure, RadialGap.E, cube_vol, smul_eq_mul,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, div_eq_mul_inv, mul_comm]

theorem centered_weights {f : Density m} {k : ℝ≥0} {δ : ℝ} (hc : centered f)
    (hl : LipschitzWith k f) (he : Face.Estimates f δ) :
    RadialGap.Weights δ 12375000 f := by
  have hb : Face.β f = 0 := funext hc.2
  have hm : (∫ z, f z ∂Face.μ m) = 0 := hc.1
  have hh : Face.L f = RadialGap.L f := mean_eq _
  have heq : Face.error f = f := by
    ext x
    simp [Face.error, hm, hb]
  have ht : RadialGap.E (RadialGap.gradSq f) =
      ∫ z, sqNorm (Face.residual f z) ∂Face.μ m := by
    rw [← mean_eq, mean, Face.μ_eq]
    apply integral_congr_ae
    have hd : ∀ᵐ z ∂(volume.restrict (cube m)), DifferentiableAt ℝ f z :=
      ae_restrict_of_ae (hl.ae_differentiableAt (μ := volume))
    filter_upwards [hd.filter_mono (Measure.ae_smul_measure_le _)] with z hz
    simp only [RadialGap.gradSq, RadialGap.energy, hz.lineDeriv_eq_fderiv, sqNorm, Face.residual,
      hb, sub_zero, Face.weighted, Face.W, Face.grad, Face.e]
  have hfirst := he.first
  have hs := he.value_sq
  rw [heq, hh] at hs hfirst
  refine ⟨?_, ?_, ?_⟩
  · rw [ht, ← hh]
    exact he.grad_sq
  · rw [← mean_eq]
    exact hs
  · rw [← mean_eq]
    exact (le_add_of_nonneg_left (integral_nonneg fun _ => Face.len_nn _)).trans hfirst

theorem fit_of_normalized {S : Set (Space (m+1))} (hn : 2 ≤ m+1) (hk : Body S)
    (ht : 0 < t) (hu : t ≤ radius (m+1)) {A : Frame (m+1)} (ha : normalized S A t)
    (hb : Face.CheegerBase m) (hs : Face.CheegerSquare m) (hc : Face.CheegerClip m) :
    defect S (A '' cube (m+1)) ≤ (16 * 12375000) * gap (unif S) := by
  have hw (i : Fin (m+1)) : RadialGap.Weights (68*t) 12375000 (RadialGap.fitted S A i) := by
    obtain ⟨hmean, hbound⟩ := ha.2.2 i
    have hosc : Face.Osc (RadialGap.fitted S A i) (68*t) := by
      intro x hx y hy
      have hx' : |RadialGap.fitted S A i x| ≤ 34*t := hbound x hx
      have hy' : |RadialGap.fitted S A i y| ≤ 34*t := hbound y hy
      linarith [(abs_le.mp hx').1, (abs_le.mp hy').2]
    have hl : ∃ k : ℝ≥0, LipschitzWith k (RadialGap.fitted S A i) := by
      rw [← RadialGap.profile_pullback]
      exact RadialGap.profile_lipschitz (hk.frame _) i
    have hcv : ConvexOn ℝ (cube m) (RadialGap.fitted S A i) := by
      rw [← RadialGap.profile_pullback]
      exact (RadialGap.profile_convex (hk.frame _) i).subset (subset_univ _) (cube_body m).convex
    obtain ⟨k, hkl⟩ := hl
    exact centered_weights hmean hkl (Face.face_estimates hcv hkl.lipschitzOnWith hosc hb hs hc)
  exact (RadialGap.fitted_body hk A hn ht.le hu (by norm_num : (0 : ℝ) < 12375000)
    (fun i => (ha.2.2 i).2) hw).2

/-- Lemma 2.2. The fitted frame centers all faces and commutes with every
signed permutation preserving the original body. -/
theorem lemma_2_2 {S : Set (Space (m+1))} (hk : Body S) (ht : 0 < t)
    (hu : t ≤ radius (m+1)) (h : sandwiched S t) :
    ∃ A : Frame (m+1), normalized S A t :=
  normalization hk ht hu h (fun _ hB => row_bound hk ht.le hu h hB.1)
    (fun _ hB => update_respects hk hB.2)

/-- Proposition 2.1 from the three product inequalities. -/
theorem fitted_of_product
    (hc : ∀ m : ℕ, 1 ≤ m → Face.CheegerBase m ∧ Face.CheegerSquare m ∧ Face.CheegerClip m) :
    Fitted (16 * 12375000) := by
  intro n hn S hk t ht hu h
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨A, hA⟩ := lemma_2_2 hk ht hu h
    obtain ⟨h₁, h₂, h₃⟩ := hc m (by omega)
    exact ⟨A, hA.1, hA.2.1, fit_of_normalized hn hk ht hu hA h₁ h₂ h₃⟩

end Fit
end CubeLocal
