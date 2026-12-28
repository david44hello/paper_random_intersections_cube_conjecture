-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Chambers
public import Midpoint.Path

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Metric
open scoped Topology RealInnerProductSpace
namespace Midpoint

variable {n : ℕ}

theorem aligns.projection {R : Eucl n ≃ₗ[ℝ] Space n} {u : Eucl n} {f : Pattern n → Bool}
    (he : aligns R u f) (hu : ‖u‖ = 1) :
    ∃ i : Fin n, f = (fun σ => σ i) ∨ f = (fun σ => !(σ i)) := by
  have hex : ∃ i : Fin n, ⟪u,R.symm (Pi.single i 1)⟫ ≠ 0 := by
    by_contra! h
    have hx : (∑ i, R u i • (Pi.single i (1:ℝ) : Space n)) = R u := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have heq : ⟪u,R.symm (R u)⟫ = 0 := by
      rw [← hx, map_sum, inner_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, real_inner_smul_right,h,mul_zero]
    rw [R.symm_apply_apply, real_inner_self_eq_norm_mul_norm, hu] at heq
    norm_num at heq
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with hn | hp
  · right
    funext σ
    have h := he.axis σ i
    cases h₁ : f σ <;> cases h₂ : σ i <;> simp [signValue,h₁,h₂] at h ⊢ <;> linarith
  · left
    funext σ
    have h := he.axis σ i
    cases h₁ : f σ <;> cases h₂ : σ i <;> simp [signValue,h₁,h₂] at h ⊢ <;> linarith

def point (R : Eucl n ≃ₗ[ℝ] Space n) (c : ℝ) (f : Pattern n → Bool) : Eucl n :=
  c⁻¹ • signedVector R f

theorem point_norm (R : Eucl n ≃ₗ[ℝ] Space n) {v : Eucl n}
    (hv : ‖v‖ = 1) (f : Pattern n → Bool) : ‖point R (firstMoment v) f‖ ≤ 1 := by
  rw [point, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (firstMoment_pos hv),
    inv_mul_le_iff₀ (firstMoment_pos hv), mul_one]
  exact signedVector_norm_le R v hv f

theorem point_projection (R : Eucl n ≃ₗ[ℝ] Space n) {u : Eucl n} (hu : ‖u‖ = 1)
    (i : Fin n) (hi : ∀ x, R x i = ⟪u,x⟫) :
    point R (firstMoment u) (fun σ => σ i) = u := by
  have hpair : ⟪u,point R (firstMoment u) (fun σ => σ i)⟫ = 1 := by
    rw [point, real_inner_smul_right, signedVector_pair]
    have he : (fun x => signValue (pattern R x i) ⟪u,x⟫) = fun x => |⟪u,x⟫| := by
      funext x
      by_cases hx : 0 ≤ ⟪u,x⟫
      · simp [signValue,pattern,hi,hx,abs_of_nonneg hx]
      · simp [signValue,pattern,hi,hx,abs_of_neg (lt_of_not_ge hx)]
    rw [he]
    exact inv_mul_cancel₀ (firstMoment_pos hu).ne'
  have hb := point_norm R hu (fun σ => σ i)
  symm
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hpos := norm_nonneg (u - point R (firstMoment u) (fun σ => σ i))
  have hs := norm_sub_sq_real u (point R (firstMoment u) (fun σ => σ i))
  rw [hu,hpair] at hs
  nlinarith [norm_nonneg (point R (firstMoment u) (fun σ => σ i))]

theorem point_neg (R : Eucl n ≃ₗ[ℝ] Space n) (c : ℝ) (f : Pattern n → Bool) :
    point R c (fun σ => !(f σ)) = -point R c f := by
  unfold point signedVector
  rw [← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : f i <;> simp [h]

theorem point_boundary (R : Eucl n ≃ₗ[ℝ] Space n) (v : Fin n → Eucl n)
    (hv : ∀ i, ‖v i‖ = 1) (hr : ∀ x i, R x i = ⟪v i,x⟫)
    {w : Eucl n} (hw : ‖w‖ = 1) (f : Pattern n → Bool)
    (hf : ‖point R (firstMoment w) f‖ = 1) :
    ∃ i, point R (firstMoment w) f = v i ∨ point R (firstMoment w) f = -v i := by
  let u := point R (firstMoment w) f
  have he : ⟪u,signedVector R f⟫ = firstMoment u := by
    have h : signedVector R f = firstMoment w • u :=
      (smul_inv_smul₀ (firstMoment_pos hw).ne' _).symm
    rw [h, real_inner_smul_right, real_inner_self_eq_norm_mul_norm,
      firstMoment_eq (show ‖u‖ = ‖w‖ from hf.trans hw.symm)]
    change ‖u‖ = 1 at hf
    rw [hf, one_mul, mul_one]
  obtain ⟨i,hi⟩ := (aligns_of_max he).projection hf
  have hproj := point_projection R (hv i) i (fun x => hr x i)
  rw [firstMoment_eq ((hv i).trans hw.symm)] at hproj
  refine ⟨i, ?_⟩
  rcases hi with rfl | rfl
  · exact .inl hproj
  · exact .inr ((point_neg R _ (fun σ => σ i)).trans (congrArg Neg.neg hproj))

theorem point_sums (A R : Eucl n ≃ₗ[ℝ] Space n) (c : ℝ) :
    SignSums (range fun f => A (point R c f)) := by
  let g (σ : Pattern n) := A (c⁻¹ • cellVector R σ)
  have he : (fun f => A (point R c f)) = signedSum Finset.univ g := by
    funext f
    rw [point, signedVector, Finset.smul_sum, map_sum, signedSum]
    apply Finset.sum_congr rfl
    intro i _
    cases f i <;> simp [g]
  rw [he]
  exact signSums_range _ _

end Midpoint
