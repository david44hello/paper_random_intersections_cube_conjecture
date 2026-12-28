-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic
public import Midpoint.Support.CubeLocal.Proofs.Fit.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit

private lemma sign_mul_self {c : ℝ} (hc : |c| = 1) : c * c = 1 := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl <;> norm_num

private lemma sign_sq {c : ℝ} (hc : |c| = 1) : c ^ 2 = 1 := by
  rw [sq, sign_mul_self hc]

open scoped Pointwise in
private lemma gauge_map_eq {n : ℕ} {K : Set (Space n)} (S : Frame n) (hSK : S '' K = K)
    (x : Space n) : gauge K (S x) = gauge K x := by
  have hmem : ∀ r : ℝ, S x ∈ r • K ↔ x ∈ r • K := by
    intro r
    simp only [mem_smul_set]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [← hSK] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, hz, S.injective (by rw [map_smul, hyx])⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨S y, hSK ▸ ⟨y, hy, rfl⟩, (map_smul S r y).symm⟩
  simp only [gauge, hmem]

open scoped Pointwise in
private lemma gauge_neg_eq {n : ℕ} {K : Set (Space n)} (hk : Body K) (x : Space n) :
    gauge K (-x) = gauge K x := by
  have hmem : ∀ r : ℝ, -x ∈ r • K ↔ x ∈ r • K := by
    intro r
    simp only [mem_smul_set]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨-y, hk.symm y hy, by rw [smul_neg, hyx, neg_neg]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, hk.symm y hy, smul_neg r y⟩
  simp only [gauge, hmem]

private lemma gauge_smul_sign {n : ℕ} {K : Set (Space n)} (hk : Body K)
    {c : ℝ} (hc : |c| = 1) (x : Space n) : gauge K (c • x) = gauge K x := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl
  · simp
  · rw [neg_one_smul]
    exact gauge_neg_eq hk x

private lemma succAbove_ne_self {m : ℕ} (i : Fin (m + 1)) (j : Fin m) : i.succAbove j ≠ i := by
  intro h
  have := congrArg (i.insertNth true (fun _ : Fin m => false) : Fin (m + 1) → Bool) h
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at this

private lemma succAbove_inj {m : ℕ} (i : Fin (m + 1)) : Function.Injective i.succAbove := by
  intro j₁ j₂ h
  have := congrArg (i.insertNth (none : Option (Fin m)) some : Fin (m + 1) → Option (Fin m)) h
  simpa [Fin.insertNth_apply_succAbove] using this

private def complEquiv {m : ℕ} (i : Fin (m + 1)) : Fin m ≃ {k : Fin (m + 1) // k ≠ i} :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, succAbove_ne_self i j⟩)
    ⟨fun _ _ h => succAbove_inj i (congrArg Subtype.val h), fun ⟨k, hk⟩ => by
      have hsurj : ∀ x : Fin (m + 1), x ≠ i → ∃ j : Fin m, i.succAbove j = x := by
        intro x
        refine i.succAboveCases ?_ ?_ x
        · intro h
          exact (h rfl).elim
        · intro j _
          exact ⟨j, rfl⟩
      rcases hsurj k hk with ⟨j, hj⟩
      exact ⟨j, Subtype.ext hj⟩⟩

private def permCompl {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    {k : Fin (m + 1) // k ≠ i} ≃ {k : Fin (m + 1) // k ≠ σ i} where
  toFun k := ⟨σ k.1, fun h => k.2 (σ.injective h)⟩
  invFun k := ⟨σ.symm k.1, fun h => k.2 ((σ.apply_symm_apply k.1).symm.trans (congrArg σ h))⟩
  left_inv k := Subtype.ext (σ.symm_apply_apply k.1)
  right_inv k := Subtype.ext (σ.apply_symm_apply k.1)

private def facePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1)) :
    Equiv.Perm (Fin m) :=
  ((complEquiv i).trans (permCompl σ i)).trans (complEquiv (σ i)).symm

private lemma succAbove_facePerm {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (i : Fin (m + 1))
    (j : Fin m) : (σ i).succAbove (facePerm σ i j) = σ (i.succAbove j) :=
  congrArg Subtype.val ((complEquiv (σ i)).apply_symm_apply (permCompl σ i (complEquiv i j)))

private lemma marginal_preimage_sign {c : ℝ} (hc : |c| = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    Face.marginal ((fun t => c * t) ⁻¹' A) = Face.marginal A := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hc with rfl | rfl
  · simp
  · have hpre : (fun t : ℝ => (-1 : ℝ) * t) ⁻¹' A = Neg.neg ⁻¹' A := by
      ext t
      simp
    rw [hpre]
    simp only [Face.marginal, Measure.smul_apply]
    congr 1
    rw [Measure.restrict_apply (measurable_neg hA), Measure.restrict_apply hA]
    have hinter : Neg.neg ⁻¹' A ∩ Icc (-1 : ℝ) 1 = Neg.neg ⁻¹' (A ∩ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
    rw [hinter, ← Measure.map_apply measurable_neg (hA.inter measurableSet_Icc),
      Measure.map_neg_eq_self]

private def signedPermMeasEquiv {m : ℕ} (τ : Equiv.Perm (Fin m)) (η : Space m)
    (hη : ∀ j, |η j| = 1) : Space m ≃ᵐ Space m where
  toFun w j := η j * w (τ j)
  invFun z j := η (τ.symm j) * z (τ.symm j)
  left_inv w := by
    ext j
    simp only [Equiv.apply_symm_apply]
    rw [← mul_assoc, sign_mul_self (hη (τ.symm j)), one_mul]
  right_inv z := by
    ext j
    simp only [Equiv.symm_apply_apply]
    rw [← mul_assoc, sign_mul_self (hη j), one_mul]
  measurable_toFun := measurable_pi_lambda fun j =>
    measurable_const.mul (measurable_pi_apply (τ j))
  measurable_invFun := measurable_pi_lambda fun j =>
    measurable_const.mul (measurable_pi_apply (τ.symm j))

private lemma signedPermMeasEquiv_apply {m : ℕ} (τ : Equiv.Perm (Fin m)) (η : Space m)
    (hη : ∀ j, |η j| = 1) (w : Space m) (j : Fin m) :
    signedPermMeasEquiv τ η hη w j = η j * w (τ j) := rfl

private lemma signedPerm_measurePreserving {m : ℕ} (τ : Equiv.Perm (Fin m)) (η : Space m)
    (hη : ∀ j, |η j| = 1) :
    MeasurePreserving (signedPermMeasEquiv τ η hη) (Face.μ m) (Face.μ m) := by
  refine ⟨(signedPermMeasEquiv τ η hη).measurable, ?_⟩
  have hmap : ∀ s : Fin m → Set ℝ, (∀ j, MeasurableSet (s j)) →
      (Face.μ m).map (signedPermMeasEquiv τ η hη) (Set.univ.pi s) =
        ∏ j, Face.marginal (s j) := by
    intro s hs
    rw [Measure.map_apply (signedPermMeasEquiv τ η hη).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (signedPermMeasEquiv τ η hη) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun k => (fun t => η (τ.symm k) * t) ⁻¹' s (τ.symm k) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, signedPermMeasEquiv_apply]
      exact ⟨fun h k => by simpa using h (τ.symm k), fun h j => by simpa using h (τ j)⟩
    rw [hpre]
    change Measure.pi (fun _ => Face.marginal) _ = _
    rw [Measure.pi_pi]
    have hmarg : ∀ k, Face.marginal ((fun t => η (τ.symm k) * t) ⁻¹' s (τ.symm k)) =
        Face.marginal (s (τ.symm k)) :=
      fun k => marginal_preimage_sign (hη (τ.symm k)) (hs (τ.symm k))
    simp_rw [hmarg]
    exact Equiv.prod_comp τ.symm (fun j => Face.marginal (s j))
  change (Face.μ m).map (signedPermMeasEquiv τ η hη) = Measure.pi fun _ => Face.marginal
  first
  | exact Measure.pi_eq hmap
  | exact (Measure.pi_eq hmap).symm
  | exact Measure.pi_eq _ hmap
  | exact (Measure.pi_eq _ hmap).symm

private lemma integral_signedPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) (η : Space m)
    (hη : ∀ j, |η j| = 1) (g : Density m) :
    (∫ w, g (signedPermMeasEquiv τ η hη w) ∂Face.μ m) = ∫ z, g z ∂Face.μ m := by
  have hmp := signedPerm_measurePreserving τ η hη
  rw [← (signedPermMeasEquiv τ η hη).measurableEmbedding.integral_map, hmp.map_eq]

private lemma one_add_mulVec_comm {n : ℕ} {K : Set (Space n)} {B : Mat n}
    (hB : respects K B) {S : Frame n} (hS : signedPermutation S) (hSK : S '' K = K)
    (x : Space n) : (1 + B).mulVec (S x) = S ((1 + B).mulVec x) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    map_add, hB S hS hSK x]

private lemma update_mulVec_apply {m : ℕ} (K : Set (Space (m + 1))) (B : Mat (m + 1))
    (v : Space (m + 1)) (i : Fin (m + 1)) :
    (update K B).mulVec v i =
      (-mean (remainder K B i)) * v i +
        ∑ j : Fin m, (-slope (remainder K B i) j) * v (i.succAbove j) := by
  change (∑ k : Fin (m + 1), update K B i k * v k) = _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [update, Matrix.of_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem update_respects {m : ℕ} {K : Set (Space (m+1))} (hk : Body K)
    {B : Mat (m+1)} (hB : respects K B) : respects K (update K B) := by
  intro S hS hSK x
  have hS' := hS
  obtain ⟨σ, ε, hε, hS_eq⟩ := hS'
  ext i
  let τ : Equiv.Perm (Fin m) := facePerm σ i
  have hτ : ∀ j : Fin m, (σ i).succAbove (τ j) = σ (i.succAbove j) := succAbove_facePerm σ i
  let η : Space m := fun j => ε i * ε (i.succAbove j)
  have hη : ∀ j, |η j| = 1 := by
    intro j
    simp only [η, abs_mul, hε i, hε (i.succAbove j), mul_one]
  let R : Space m ≃ᵐ Space m := signedPermMeasEquiv τ η hη
  have htheta : ∀ w : Space m, theta i (R w) = ε i • S (theta (σ i) w) := by
    intro w
    ext k
    refine i.succAboveCases ?_ ?_ k
    · simp only [theta, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, hS_eq, mul_one]
      exact (sign_mul_self (hε i)).symm
    · intro j
      simp only [theta, Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul, hS_eq,
        ← hτ j, R, signedPermMeasEquiv_apply, η]
      ring
  have hrem : ∀ w : Space m, remainder K B i (R w) = remainder K B (σ i) w := by
    intro w
    unfold remainder
    rw [htheta w, Matrix.mulVec_smul, one_add_mulVec_comm hB hS hSK]
    have h1 : gauge K (ε i • S ((1 + B).mulVec (theta (σ i) w))) =
        gauge K ((1 + B).mulVec (theta (σ i) w)) := by
      rw [gauge_smul_sign hk (hε i), gauge_map_eq S hSK]
    have h2 : (ε i • S ((1 + B).mulVec (theta (σ i) w))) i =
        ((1 + B).mulVec (theta (σ i) w)) (σ i) := by
      simp only [Pi.smul_apply, smul_eq_mul, hS_eq]
      rw [← mul_assoc, sign_mul_self (hε i), one_mul]
    rw [h1, h2]
  have hmean : mean (remainder K B i) = mean (remainder K B (σ i)) := by
    unfold mean
    rw [← integral_signedPerm τ η hη (remainder K B i)]
    simp_rw [show ∀ w, remainder K B i (signedPermMeasEquiv τ η hη w) =
      remainder K B (σ i) w from hrem]
  have hslope : ∀ j : Fin m,
      slope (remainder K B i) j =
        ε i * ε (i.succAbove j) * slope (remainder K B (σ i)) (τ j) := by
    intro j
    unfold slope mean
    rw [← integral_signedPerm τ η hη (fun z => z j * Face.W z j * remainder K B i z)]
    have hfun : (fun w : Space m =>
        R w j * Face.W (R w) j * remainder K B i (R w)) =
        fun w : Space m =>
          η j * (w (τ j) * Face.W w (τ j) * remainder K B (σ i) w) := by
      ext w
      have hW : Face.W (R w) j = Face.W w (τ j) := by
        simp only [Face.W, R, signedPermMeasEquiv_apply, mul_pow, sign_sq (hη j), one_mul]
      rw [hW, hrem w]
      simp only [R, signedPermMeasEquiv_apply]
      ring
    change 15 / 2 * (∫ w, R w j * Face.W (R w) j * remainder K B i (R w) ∂Face.μ m) = _
    rw [hfun, integral_const_mul]
    simp only [η]
    ring
  rw [hS_eq, update_mulVec_apply, update_mulVec_apply]
  have hsum : ∑ j : Fin m, -slope (remainder K B i) j * S x (i.succAbove j) =
      ε i * ∑ j : Fin m, -slope (remainder K B (σ i)) j * x ((σ i).succAbove j) := by
    calc
      ∑ j : Fin m, -slope (remainder K B i) j * S x (i.succAbove j)
          = ∑ j : Fin m,
              ε i * (-slope (remainder K B (σ i)) (τ j) * x ((σ i).succAbove (τ j))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hslope j, hS_eq, ← hτ j]
            have h1 : -(ε i * ε (i.succAbove j) * slope (remainder K B (σ i)) (τ j)) *
                (ε (i.succAbove j) * x ((σ i).succAbove (τ j))) =
                ε i * (ε (i.succAbove j) * ε (i.succAbove j)) *
                  (-slope (remainder K B (σ i)) (τ j) * x ((σ i).succAbove (τ j))) := by
              ring
            rw [h1, sign_mul_self (hε (i.succAbove j)), mul_one]
      _ = ε i * ∑ j : Fin m,
            -slope (remainder K B (σ i)) (τ j) * x ((σ i).succAbove (τ j)) := by
            rw [← Finset.mul_sum]
      _ = ε i * ∑ j : Fin m,
            -slope (remainder K B (σ i)) j * x ((σ i).succAbove j) := by
            rw [Equiv.sum_comp τ
              (fun j => -slope (remainder K B (σ i)) j * x ((σ i).succAbove j))]
  rw [hsum, hmean, hS_eq]
  ring

end Fit

end CubeLocal
