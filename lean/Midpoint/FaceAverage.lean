-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.RayWeights

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.RadialGap (theta profile rad ray_mem ray_mem_cube rad_pos)
open scoped Topology
namespace Midpoint
variable {m n : ℕ} {K : Set (Space (m+1))}

def rayIntegral (K : Set (Space (m+1))) (i : Fin (m+1)) (z : Space m) :=
  ∫ r in rad K i z..1, r^m * totalWeight (r • theta i z)

theorem rayIntegral_cont (hK : Body K) (i : Fin (m+1)) : Continuous (rayIntegral K i) := by
  have hr : Continuous (rad K i) :=
    ((continuous_gauge hK.convex (mem_interior_iff_mem_nhds.mp (zero_interior hK))).comp
      (RadialGap.theta_continuous i)).inv₀ fun z =>
        (RadialGap.gauge_theta_pos hK (zero_interior hK) i z).ne'
  have hθ := RadialGap.theta_continuous i
  have he : rayIntegral K i = fun z => -(∫ r in (1:ℝ)..rad K i z,
      r^m * totalWeight (r • theta i z)) := by
    funext z
    rw [rayIntegral,intervalIntegral.integral_symm]
  rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z r => r^m * totalWeight (r • theta i z)) (by unfold Function.uncurry; fun_prop) hr).neg

theorem face_E (f : Space n → ℝ) :
    RadialGap.E f = ∫ x, f x ∂Face.μ n := by
  rw [RadialGap.E,cube_vol,← integral_cube_restrict (cube_body n).compact.measurableSet Subset.rfl,
    Measure.restrict_eq_self_of_ae_mem (Face.ae_cube n)]

theorem hole_ray (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1))
    {z : Space m} (hz : z ∈ cube m) :
    (∫ r in Ioi (0:ℝ), r^m * (cube (m+1) \ K).indicator totalWeight (r • theta i z)) =
      rayIntegral K i z := by
  obtain ⟨hp,hr⟩ := radius_bounds hK hq i hz
  rw [rayIntegral,intervalIntegral.integral_of_le hr]
  have hs : Ioc (rad K i z) 1 ⊆ Ioi (0:ℝ) := fun r h => hp.trans h.1
  have h : (∫ r in Ioi (0:ℝ), (Ioc (rad K i z) 1).indicator
      (fun t => t^m * totalWeight (t • theta i z)) r) =
      ∫ r in Ioc (rad K i z) 1, r^m * totalWeight (r • theta i z) := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hs]
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r h₀
  have he : r • theta i z ∈ cube (m+1) \ K ↔ r ∈ Ioc (rad K i z) 1 := by
    rw [Set.mem_sdiff,ray_mem hK (zero_interior hK) _ _ (le_of_lt h₀),
      ray_mem_cube i hz (le_of_lt h₀),not_le,mem_Ioc,and_comm]
  dsimp only
  by_cases ht : r ∈ Ioc (rad K i z) 1
  · rw [indicator_of_mem (he.mpr ht),indicator_of_mem ht]
  rw [indicator_of_notMem (mt he.mp ht),indicator_of_notMem ht,mul_zero]

theorem M_faces (hK : Body K) (hq : K ⊆ cube (m+1)) :
    M K = ∑ i, ∫ z, rayIntegral K i z ∂Face.μ m := by
  let S := cube (m+1) \ K
  have hm : MeasurableSet S := (cube_body _).compact.measurableSet.diff hK.compact.measurableSet
  have hi : Integrable (S.indicator totalWeight) :=
    (integrable_indicator_iff hm).mpr
      ((totalWeight_cont.continuousOn.integrableOn_compact (cube_body _).compact).mono_set
        sdiff_subset)
  have he : ∀ x, S.indicator totalWeight (-x) = S.indicator totalWeight x := by
    intro x
    have h : -x ∈ S ↔ x ∈ S := by
      simp only [S,Set.mem_sdiff,RadialGap.neg_mem_body hK,RadialGap.neg_mem_body (cube_body _)]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx]
      simp [totalWeight,weight_even]
    rw [indicator_of_notMem (mt h.mp hx),indicator_of_notMem hx]
  have hf := RadialGap.ratio_from_rays hi (totalWeight_cont.measurable.indicator hm) he 1
    (rayIntegral K) (fun i z hz => by rw [one_mul]; exact hole_ray hK hq i hz)
  simp only [one_mul,RadialGap.avg,face_E] at hf
  rw [integral_indicator hm,cube_vol,mul_comm ((↑(m+1:ℕ)):ℝ),show ∀ x y z : ℝ, x/(y*z) = x/y/z by intros; ring] at hf
  rw [M,uniform_cube_eq,integral_cube_restrict hm sdiff_subset]
  exact (div_left_inj₀ (by positivity : ((↑(m+1:ℕ)):ℝ) ≠ 0)).mp hf

theorem loss_faces (hK : Body K) :
    loss K = ∑ i, ∫ z, RadialGap.H (m+1) (profile K i z) ∂Face.μ m := by
  have h := RadialGap.deficit_identity hK (zero_interior hK)
  simp only [RadialGap.a,cube_vol,RadialGap.avg,face_E] at h
  rw [mul_div_cancel₀ _ (by positivity : ((↑(m+1:ℕ)):ℝ) ≠ 0)] at h
  exact h

end Midpoint
