-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Moment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Metric
open scoped Topology RealInnerProductSpace
namespace Midpoint

variable {n : ℕ}

def strictChamber (R : Eucl n ≃ₗ[ℝ] Space n) (σ : Pattern n) : Set (Eucl n) :=
  {x | ∀ i, 0 < signValue (σ i) (R x i)}

theorem strictChamber_open (R : Eucl n ≃ₗ[ℝ] Space n) (σ : Pattern n) :
    IsOpen (strictChamber R σ) := by
  rw [show strictChamber R σ = ⋂ i, {x | 0 < signValue (σ i) (R x i)} by
    ext; simp [strictChamber]]
  apply isOpen_iInter_of_finite
  intro i
  have hc := (continuous_apply i).comp R.continuous_of_finiteDimensional
  exact isOpen_lt continuous_const (by cases h : σ i <;> simp [signValue] <;>
    exact hc)

theorem pattern_chamber {R : Eucl n ≃ₗ[ℝ] Space n} {σ : Pattern n}
    {x : Eucl n} (hx : x ∈ strictChamber R σ) : pattern R x = σ := by
  funext i
  have h := hx i
  cases he : σ i <;> simp [signValue,he] at h
  · simp [pattern, h]
  · simp [pattern, h.le]

def aligns (R : Eucl n ≃ₗ[ℝ] Space n) (u : Eucl n) (f : Pattern n → Bool) : Prop :=
  ∀ᵐ x ∂volume.restrict (unitBall n), signValue (f (pattern R x)) ⟪u,x⟫ = |⟪u,x⟫|

theorem aligns_of_max {R : Eucl n ≃ₗ[ℝ] Space n} {u : Eucl n} {f : Pattern n → Bool}
    (he : ⟪u,signedVector R f⟫ = firstMoment u) : aligns R u f := by
  rw [signedVector_pair, firstMoment] at he
  have hi := (show Integrable (fun x => |⟪u,x⟫|) (volume.restrict (unitBall n))
    from moment_integrable u).sub (sign_integrable R u f)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun x =>
    sub_nonneg.mpr (signValue_le (f (pattern R x)) ⟪u,x⟫))) hi).mp
    (by rw [integral_sub (moment_integrable u) (sign_integrable R u f), he, sub_self])
  filter_upwards [hz] with x hx
  exact (sub_eq_zero.mp hx).symm

theorem signValue_mul (b : Bool) (c x : ℝ) :
    signValue b (c*x) = c * signValue b x := by
  cases b <;> simp [signValue]

theorem aligns.strict {R : Eucl n ≃ₗ[ℝ] Space n} {u : Eucl n} {f : Pattern n → Bool}
    (he : aligns R u f) {σ : Pattern n} {x : Eucl n} (hx : x ∈ strictChamber R σ) :
    0 ≤ signValue (f σ) ⟪u,x⟫ := by
  let U := strictChamber R σ ∩ ball (0 : Eucl n) 1
  have ho : IsOpen U := (strictChamber_open R σ).inter isOpen_ball
  have hsub : U ⊆ unitBall n := inter_subset_right.trans ball_subset_closedBall
  have ha : (fun y => signValue (f σ) ⟪u,y⟫) =ᵐ[volume.restrict U] (fun y => |⟪u,y⟫|) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub he,
      ae_restrict_mem ho.measurableSet] with y h hy
    rwa [pattern_chamber hy.1] at h
  have hc : Continuous (fun y => signValue (f σ) ⟪u,y⟫) := by
    cases hf : f σ <;> simp [signValue] <;> fun_prop
  have h := Measure.eqOn_open_of_ae_eq ha ho hc.continuousOn
    (by fun_prop : ContinuousOn (fun y => |⟪u,y⟫|) U)
  let a := (‖x‖ + 1)⁻¹
  have ha' : 0 < a := by unfold a; positivity
  have hm : a • x ∈ U := by
    constructor
    · intro i
      rw [map_smul, Pi.smul_apply, smul_eq_mul, signValue_mul]
      exact mul_pos ha' (hx i)
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ha']
      unfold a
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
  have hnn : 0 ≤ signValue (f σ) ⟪u,a • x⟫ := (abs_nonneg _).trans_eq (h hm).symm
  rw [real_inner_smul_right, signValue_mul] at hnn
  exact nonneg_of_mul_nonneg_right hnn ha'

theorem aligns.closed {R : Eucl n ≃ₗ[ℝ] Space n} {u : Eucl n} {f : Pattern n → Bool}
    (he : aligns R u f) (σ : Pattern n) (y : Space n)
    (hy : ∀ i, 0 ≤ signValue (σ i) (y i)) :
    0 ≤ signValue (f σ) ⟪u,R.symm y⟫ := by
  let w : Space n := fun i => signValue (σ i) 1
  have hc : Continuous (fun t : ℝ => signValue (f σ) ⟪u,R.symm (y + t • w)⟫) := by
    have hR := R.symm.continuous_of_finiteDimensional
    cases hf : f σ <;> simp [signValue] <;> fun_prop
  have ht := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  simp only [ContinuousWithinAt, zero_smul, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
  apply he.strict
  intro i
  rw [R.apply_symm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := hy i
  unfold w
  cases hi : σ i <;> simp [signValue,hi] at h ⊢ <;> linarith

theorem aligns.axis {R : Eucl n ≃ₗ[ℝ] Space n} {u : Eucl n} {f : Pattern n → Bool}
    (he : aligns R u f) (σ : Pattern n) (i : Fin n) :
    0 ≤ signValue (f σ) (signValue (σ i) ⟪u,R.symm (Pi.single i 1)⟫) := by
  let y : Space n := signValue (σ i) 1 • (Pi.single i 1 : Space n)
  have hy (j) : 0 ≤ signValue (σ j) (y j) := by
    by_cases h : j = i
    · subst j
      cases hσ : σ i <;> simp [y, signValue, hσ]
    · have hy : y j = 0 := by unfold y; rw [Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
      simp [hy, signValue]
  have h := he.closed σ y hy
  unfold y at h
  rw [map_smul, real_inner_smul_right] at h
  cases hσ : σ i <;> simpa [signValue,hσ] using h

end Midpoint
