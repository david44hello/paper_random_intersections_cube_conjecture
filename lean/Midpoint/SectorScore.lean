-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FaceShrink

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open CubeLocal.RadialGap (profile rad theta ray_mem_cube)
variable {m : ℕ} {K : Set (Space (m+1))}

def slopeCost (m : ℕ) : ℝ := 3*(m+1:ℝ)*(m+2:ℝ)

theorem slopeCost_nn (m : ℕ) : 0 ≤ slopeCost m := by unfold slopeCost; positivity

theorem score_ray_point (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Face.D z - slopeCost m * (1-t) ≤ t^m * score (t • theta i z) := by
  have hθ : theta i z ∈ cube (m+1) := by
    simpa using (ray_mem_cube i hz (zero_le_one (α := ℝ))).mpr le_rfl
  have hh := RadialGap.sqNorm_theta i z
  change 3*sqNorm (theta i z) = ((m+1:ℕ):ℝ)+2 + Face.D z at hh
  have hs := mul_le_mul_of_nonneg_left (sqNorm_le hθ)
    (sub_nonneg.mpr (pow_le_one₀ ht ht' (n := m+2)))
  have hw := mul_le_mul_of_nonneg_right (pow_width ht (m+2)) (Nat.cast_nonneg (α := ℝ) (m+1))
  have hb := mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht' (n := m))
    (by positivity : (0:ℝ) ≤ ((m+1:ℕ):ℝ)+2)
  rw [score,RadialGap.sqNorm_smul]
  unfold slopeCost
  rw [pow_add] at hs hw
  push_cast at *
  linarith only [hh,hs,hw,hb]

theorem score_ray_lower (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1))
    {z : Space m} (hz : z ∈ cube m) :
    Face.D z * profile K i z - (slopeCost m+3*m)*(profile K i z)^2 ≤ alongRay K i score z := by
  let f := profile K i z
  let r := rad K i z
  have hp : 0 ≤ f := profile_nn hK hq i hz
  obtain ⟨hr,hr'⟩ := radius_bounds hK hq i hz
  obtain ⟨hw,he⟩ := profile_width hK hq i hz
  have h₁ : (∫ _ in r..1, Face.D z - slopeCost m * f) ≤ alongRay K i score z := by
    refine intervalIntegral.integral_mono_on hr' intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro t ht
    refine le_trans ?_ (score_ray_point i hz (hr.le.trans ht.1) ht.2)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((sub_le_sub_left ht.1 1).trans hw)
      (slopeCost_nn m)) _
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  have h₂ : Face.D z ≤ 3*m := by unfold Face.D; linarith [sqNorm_le hz]
  have h₃ : f-(1-r) ≤ f^2 := by
    change 1-r = r*f at he
    change 1-r ≤ f at hw
    nlinarith
  have h₄ := (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hw)).trans
    (mul_le_mul_of_nonneg_right h₃ (by positivity))
  have h₅ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hp) (slopeCost_nn m)
  unfold f r at *
  linarith only [h₁,h₄,h₅]

theorem sector_score (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K : Set (Space (m+1)), Body K → K ⊆ cube (m+1) → contacts K → loss K < ε →
      ∀ i, c*(Face.μ (m+1)).real (sector K i) + C * sectorDepth K i ≤
        ∫ x in sector K i, score x ∂Face.μ (m+1) := by
  let R := slopeCost m + 3*m + C
  have hR : 0 < R := by unfold R slopeCost; positivity
  let c := 1/(2*shrinkFactor m)
  have hc : 0 < c := by have := shrinkFactor_pos m; unfold c; positivity
  let δ := min 1 (c/R)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc hR)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδc : R*δ ≤ c := by rw [mul_comm]; exact (le_div_iff₀ hR).mp (min_le_right _ _)
  refine ⟨(δ/2)^(m+1)/2,c,by positivity,hc,?_⟩
  intro K hK hq hax hp i
  let f := profile K i
  obtain ⟨l,hl⟩ := RadialGap.profile_lipschitz hK i
  have hf : Continuous f := hl.continuous
  have hr (z : Space m) (hz : z ∈ cube m) : f z ∈ Icc (0:ℝ) δ :=
    ⟨profile_nn hK hq i hz,small_profile hK hq hδ hδ' hp i hz⟩
  have ho : Face.Osc f δ := fun x hx y hy =>
    (sub_le_self _ (hr x hx).1).trans (hr y hy).2
  have he := face_shrink_moment ((RadialGap.profile_convex hK i).subset (subset_univ _)
    (cube_body _).convex) hl (profile_center hK hq hax i) ho
  have hh : 2*c*(∫ z, f z ∂Face.μ m) ≤ Face.L f := by
    rw [show 2*c = (shrinkFactor m)⁻¹ by have := shrinkFactor_pos m; unfold c; field_simp,
      inv_mul_le_iff₀ (shrinkFactor_pos m)]
    exact he
  have hd : Continuous (Face.D (n := m)) := by unfold Face.D sqNorm; fun_prop
  have hu : (∫ z, Face.D z * f z - (slopeCost m+3*m)*(f z)^2 ∂Face.μ m) ≤
      ∫ z, alongRay K i score z ∂Face.μ m :=
    Face.mono (by fun_prop) (alongRay_cont hK _ score_cont) (fun _ hz => score_ray_lower hK hq i hz)
  rw [integral_sub (Face.int (by fun_prop)) (Face.int (by fun_prop)),integral_const_mul] at hu
  have hv : (∫ z, R*(f z)^2 ∂Face.μ m) ≤ ∫ z, c*f z ∂Face.μ m := by
    refine Face.mono (by fun_prop) (by fun_prop) ?_
    intro z hz
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hr z hz).2 hR.le).trans hδc) (hr z hz).1
  rw [integral_const_mul,integral_const_mul] at hv
  have hm := mul_le_mul_of_nonneg_left (sector_mass_le hK hq i) hc.le
  have hdep := mul_le_mul_of_nonneg_left (sector_depth_le hK hq i) hC
  rw [sector_integral hK hq i score_cont (by simp [score,sqNorm])]
  unfold Face.L at hh
  unfold R at hv
  unfold f at *
  linarith only [hm,hdep,hu,hv,hh]

end Midpoint
