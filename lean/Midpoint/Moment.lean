-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.John

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Metric
open scoped Topology RealInnerProductSpace
namespace Midpoint

variable {n : ℕ}

def unitBall (n : ℕ) : Set (Eucl n) := closedBall 0 1

def firstMoment (u : Eucl n) : ℝ := ∫ x in unitBall n, |⟪u,x⟫|

theorem moment_integrable (u : Eucl n) :
    IntegrableOn (fun x => |⟪u,x⟫|) (unitBall n) :=
  (by fun_prop : Continuous fun x => |⟪u,x⟫|).continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)

theorem firstMoment_pos {u : Eucl n} (hu : ‖u‖ = 1) : 0 < firstMoment u := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => abs_nonneg ⟪u,x⟫) (moment_integrable u)).mpr
  have hc : Continuous (fun x => |⟪u,x⟫|) := by fun_prop
  refine lt_of_lt_of_le ((hc.isOpen_support.inter isOpen_ball).measure_pos volume ?_)
    (measure_mono (inter_subset_inter_right _ (ball_subset_closedBall (x := (0 : Eucl n))
      (ε := 1))))
  refine ⟨(1/2:ℝ) • u, ?_, ?_⟩
  · simp [Function.mem_support, real_inner_smul_right, hu]
  · rw [mem_ball_zero_iff, norm_smul, hu, Real.norm_eq_abs]
    norm_num

theorem firstMoment_eq {u v : Eucl n} (h : ‖u‖ = ‖v‖) : firstMoment u = firstMoment v := by
  let T := (ℝ ∙ (u - v))ᗮ.reflection
  have hv : T u = v := Submodule.reflection_sub h
  have hT : T ⁻¹' unitBall n = unitBall n := by
    ext x
    simp [unitBall]
  have he := T.measurePreserving.setIntegral_preimage_emb
    T.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun x => |⟪v,x⟫|) (unitBall n)
  rw [hT] at he
  have hh (x : Eucl n) : ⟪v,T x⟫ = ⟪u,x⟫ := by rw [← hv, T.inner_map_map]
  simp_rw [hh] at he
  exact he

abbrev Pattern (n : ℕ) := Fin n → Bool

def pattern (R : Eucl n ≃ₗ[ℝ] Space n) (x : Eucl n) : Pattern n :=
  fun i => decide (0 ≤ R x i)

theorem measurable_pattern (R : Eucl n ≃ₗ[ℝ] Space n) : Measurable (pattern R) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : MeasurableSet {x | 0 ≤ R x i} :=
    (isClosed_le continuous_const
      ((continuous_apply i).comp R.continuous_of_finiteDimensional)).measurableSet
  have he : (fun x => pattern R x i) = (fun x => if 0 ≤ R x i then true else false) := by
    funext x
    by_cases h : 0 ≤ R x i <;> simp [pattern,h]
  rw [he]
  exact Measurable.ite h measurable_const measurable_const

def cellVector (R : Eucl n ≃ₗ[ℝ] Space n) (σ : Pattern n) : Eucl n :=
  ∫ x in unitBall n, ({x | pattern R x = σ} : Set (Eucl n)).indicator id x

def signedVector (R : Eucl n ≃ₗ[ℝ] Space n) (f : Pattern n → Bool) : Eucl n :=
  ∑ σ, if f σ then cellVector R σ else -cellVector R σ

def signValue (b : Bool) (a : ℝ) : ℝ := if b then a else -a

theorem signValue_le (b : Bool) (a : ℝ) : signValue b a ≤ |a| := by
  cases b
  · exact neg_le_abs _
  · exact le_abs_self _

theorem cell_integrable (R : Eucl n ≃ₗ[ℝ] Space n) (σ : Pattern n) :
    IntegrableOn (({x | pattern R x = σ} : Set (Eucl n)).indicator id) (unitBall n) :=
  (continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).indicator
    ((measurable_pattern R) (measurableSet_singleton σ))

theorem signedVector_pair (R : Eucl n ≃ₗ[ℝ] Space n) (u : Eucl n) (f : Pattern n → Bool) :
    ⟪u,signedVector R f⟫ =
      ∫ x in unitBall n, signValue (f (pattern R x)) ⟪u,x⟫ := by
  classical
  let F := fun (σ : Pattern n) (x : Eucl n) =>
    signValue (f σ) ⟪u,({y | pattern R y = σ} : Set (Eucl n)).indicator id x⟫
  have hi (σ : Pattern n) : IntegrableOn (F σ) (unitBall n) := by
    have h := Integrable.const_inner (𝕜 := ℝ) u (cell_integrable R σ)
    unfold F signValue
    cases f σ <;> simp <;> exact h
  have hsum (x : Eucl n) : (∑ σ, F σ x) = signValue (f (pattern R x)) ⟪u,x⟫ := by
    rw [Finset.sum_eq_single (pattern R x)]
    · simp [F]
    · intro b _ hb
      simp [F, Ne.symm hb, signValue]
    · simp
  rw [signedVector, inner_sum]
  simp_rw [← hsum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro σ _
  have h := integral_inner (𝕜 := ℝ) (cell_integrable R σ) u
  unfold cellVector F signValue
  cases f σ <;> simp [integral_neg, h]

theorem sign_integrable (R : Eucl n ≃ₗ[ℝ] Space n) (u : Eucl n) (f : Pattern n → Bool) :
    IntegrableOn (fun x => signValue (f (pattern R x)) ⟪u,x⟫) (unitBall n) := by
  have h : IntegrableOn (fun x => ⟪u,x⟫) (unitBall n) :=
    (by fun_prop : Continuous fun x => ⟪u,x⟫).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hm : MeasurableSet {x | f (pattern R x) = true} :=
    ((measurable_of_finite f).comp (measurable_pattern R)) (measurableSet_singleton true)
  have hi : Integrable (fun x => ⟪u,x⟫) (volume.restrict (unitBall n)) := h
  refine ((hi.indicator hm).add (hi.neg.indicator hm.compl)).congr ?_
  filter_upwards with x
  by_cases hx : f (pattern R x) = true <;> simp [signValue,hx]

theorem signedVector_norm_le (R : Eucl n ≃ₗ[ℝ] Space n) (v : Eucl n)
    (hv : ‖v‖ = 1) (f : Pattern n → Bool) : ‖signedVector R f‖ ≤ firstMoment v := by
  let z := signedVector R f
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    exact (firstMoment_pos hv).le
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hz
  have he : ⟪u,z⟫ = ‖z‖ := by
    rw [show u = ‖z‖⁻¹ • z from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  change ‖z‖ ≤ _
  rw [← he, firstMoment_eq (hv.trans hu.symm)]
  change ⟪u,signedVector R f⟫ ≤ _
  rw [signedVector_pair, firstMoment]
  exact integral_mono_ae (sign_integrable R u f) (moment_integrable u)
    (Eventually.of_forall fun _ => signValue_le _ _)

end Midpoint
