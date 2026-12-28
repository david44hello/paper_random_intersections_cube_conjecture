-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerWeights
public import Midpoint.FaceEstimate
public import Midpoint.Support.CubeLocal.Proofs.RadialGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.RadialGap (theta profile rad ray_mem ray_mem_cube rad_pos)
open scoped Topology
namespace Midpoint
variable {m n : ℕ} {K : Set (Space (m+1))}

theorem radius_bounds (hK : Body K) (hq : K ⊆ cube (m+1))
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    0 < rad K i z ∧ rad K i z ≤ 1 := by
  have hp := rad_pos hK (zero_interior hK) i z
  exact ⟨hp,(ray_mem_cube i hz hp.le).mp (hq ((ray_mem hK (zero_interior hK) i z hp.le).mpr le_rfl))⟩

theorem profile_eq (K : Set (Space (m+1))) (i : Fin (m+1)) (z : Space m) :
    profile K i z = (rad K i z)⁻¹ - 1 := by
  simp [profile,rad,RadialGap.theta]

theorem profile_nn (hK : Body K) (hq : K ⊆ cube (m+1))
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) : 0 ≤ profile K i z := by
  obtain ⟨hp,h⟩ := radius_bounds hK hq i hz
  rw [profile_eq]
  exact sub_nonneg.mpr (one_le_inv₀ hp |>.mpr h)

theorem profile_center (hK : Body K) (hq : K ⊆ cube (m+1)) (hc : contacts K)
    (i : Fin (m+1)) : profile K i 0 = 0 := by
  have hθ : theta i (0:Space m) = Pi.single i (1:ℝ) := by
    ext j
    refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [RadialGap.theta]
  have hr : 1 ≤ rad K i 0 := (ray_mem hK (zero_interior hK) i 0 zero_le_one).mp
    (by rw [one_smul,hθ]; exact hc i)
  have hz : (0:Space m) ∈ cube m := cube_mem.mpr (by simp)
  rw [profile_eq,le_antisymm (radius_bounds hK hq i hz).2 hr,inv_one,sub_self]

theorem small_profile (hK : Body K) (hq : K ⊆ cube (m+1))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hp : loss K < (δ/2)^(m+1)/2)
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) : profile K i z ≤ δ := by
  let b := 1-δ/2
  have hb : 0 < b := by unfold b; linarith
  let s := b • theta i z
  have hθ : theta i z ∈ cube (m+1) := by
    simpa using (ray_mem_cube i hz (zero_le_one (α := ℝ))).mpr le_rfl
  have hle (j : Fin (m+1)) : |s j| ≤ b := by
    change |b * theta i z j| ≤ b
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_of_le_one_right hb.le (cube_mem.mp hθ j)
  have hs : ∀ j, |s j| < 1 := fun j => (hle j).trans_lt (by unfold b; linarith)
  have hr : (δ/2)^(m+1) ≤ radiusProduct s := by
    have h : (δ/2)^(m+1) = ∏ _ : Fin (m+1), δ/2 := by simp [div_pow]
    rw [h]
    unfold radiusProduct
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j _ => by have h := hle j; unfold b at h; linarith)
  have hmem : s ∈ K := by
    by_contra h
    have he : lens K s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply h
      have ht := hK.convex hx.1 (hK.symm _ hx.2)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      rwa [show ((1:ℝ)/2) • (x+s) + ((1:ℝ)/2) • -(x-s) = s by module] at ht
    have h' := rejected_density_le hK hq hs
    rw [rejected,← lens_ratio hK hq hs,he] at h'
    simp [vol] at h'
    linarith
  have hl : b ≤ rad K i z := (ray_mem hK (zero_interior hK) i z hb.le).mp hmem
  rw [profile_eq,sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (hb.trans_le hl)]
  unfold b at hl
  nlinarith

theorem profile_width (hK : Body K) (hq : K ⊆ cube (m+1))
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    1 - rad K i z ≤ profile K i z ∧
    1 - rad K i z = rad K i z * profile K i z := by
  obtain ⟨hr,hr'⟩ := radius_bounds hK hq i hz
  have he : 1 - rad K i z = rad K i z * profile K i z := by
    rw [profile_eq,mul_sub,mul_inv_cancel₀ hr.ne',mul_one]
  exact ⟨he.trans_le (mul_le_of_le_one_left (profile_nn hK hq i hz) hr'),he⟩

theorem pow_width {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    1 - r^n ≤ n*(1-r) := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ r-1) n
  rw [add_sub_cancel] at h
  linarith

theorem H_le_profile (hK : Body K) (hq : K ⊆ cube (m+1))
    (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m) :
    RadialGap.H (m+1) (profile K i z) ≤ profile K i z := by
  obtain ⟨hr,_⟩ := radius_bounds hK hq i hz
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < ((m+1:ℕ):ℝ) by positivity)).mp
  rw [RadialGap.mul_H (Nat.succ_pos m),← RadialGap.rad_pow]
  exact (pow_width hr.le _).trans
    (mul_le_mul_of_nonneg_left (profile_width hK hq i hz).1 (by positivity))

end Midpoint
