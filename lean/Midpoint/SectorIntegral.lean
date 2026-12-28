-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.CutDepth

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open CubeLocal.RadialGap (theta profile rad cone ray_mem ray_mem_cube)
variable {m n : ℕ} {K : Set (Space (m+1))}

def sector (B : Set (Space n)) (i : Fin n) :=
  (cube n \ B) ∩ {x | ∀ j, |x j| ≤ |x i|}

theorem sector_meas {B : Set (Space n)} (hB : Body B) (i : Fin n) :
    MeasurableSet (sector B i) := by
  refine ((cube_body _).compact.measurableSet.diff hB.compact.measurableSet).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_pi_apply j).abs (measurable_pi_apply i).abs

def alongRay (K : Set (Space (m+1))) (i : Fin (m+1)) (g : Density (m+1)) (z : Space m) :=
  ∫ r in rad K i z..1, r^m * g (r • theta i z)

@[fun_prop] theorem alongRay_cont (hK : Body K) (i : Fin (m+1)) {g : Density (m+1)}
    (hg : Continuous g) : Continuous (alongRay K i g) := by
  have hr : Continuous (rad K i) :=
    ((continuous_gauge hK.convex (mem_interior_iff_mem_nhds.mp (zero_interior hK))).comp
      (RadialGap.theta_continuous i)).inv₀ fun z =>
        (RadialGap.gauge_theta_pos hK (zero_interior hK) i z).ne'
  have hθ := RadialGap.theta_continuous i
  have he : alongRay K i g = fun z => -(∫ r in (1:ℝ)..rad K i z,
      r^m * g (r • theta i z)) := by
    funext z
    rw [alongRay,intervalIntegral.integral_symm]
  rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z r => r^m * g (r • theta i z)) ((continuous_snd.pow m).mul (hg.comp (continuous_snd.smul (hθ.comp continuous_fst)))) hr).neg

theorem sector_ray (g : Density (m+1)) (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1))
    {z : Space m} (hz : z ∈ cube m) :
    (∫ r in Ioi (0:ℝ), r^m * (cube (m+1) \ K).indicator g (r • theta i z)) =
      alongRay K i g z := by
  obtain ⟨hp,hr⟩ := radius_bounds hK hq i hz
  rw [alongRay,intervalIntegral.integral_of_le hr]
  have hs : Ioc (rad K i z) 1 ⊆ Ioi (0:ℝ) := fun r h => hp.trans h.1
  have h : (∫ r in Ioi (0:ℝ), (Ioc (rad K i z) 1).indicator
      (fun t => t^m * g (t • theta i z)) r) =
      ∫ r in Ioc (rad K i z) 1, r^m * g (r • theta i z) := by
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


theorem sector_cone {B : Set (Space n)} (hB : Body B) (i : Fin n)
    {g : Density n} (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    (∫ x in sector B i, g x) =
    2 * ∫ x in cone i, (cube n \ B).indicator g x := by
  let S := cube n \ B
  let G := S.indicator g
  let H := (cone i).indicator G
  have hs : MeasurableSet S := (cube_body _).compact.measurableSet.diff hB.compact.measurableSet
  have hi : Integrable H := ((integrable_indicator_iff hs).mpr
    ((hg.continuousOn.integrableOn_compact (cube_body _).compact).mono_set sdiff_subset)).indicator
    (RadialGap.measurable_cone i)
  have hh : Integrable (fun x => H (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have eq (x : Space n) : (sector B i).indicator g x = H x + H (-x) := by
    have hn : -x ∈ S ↔ x ∈ S := by
      simp only [S,Set.mem_sdiff,RadialGap.neg_mem_body hB,RadialGap.neg_mem_body (cube_body _)]
    by_cases hx : x ∈ S
    · have hz : x ≠ 0 := fun hz => hx.2 (hz.symm ▸ interior_subset (zero_interior hB))
      by_cases ha : ∀ j, |x j| ≤ |x i|
      · rw [indicator_of_mem (show x ∈ sector B i from ⟨hx,ha⟩)]
        have hnz : x i ≠ 0 := by
          intro ht
          apply hz
          ext j
          simpa [ht] using ha j
        rcases hnz.lt_or_gt with ht|ht
        · have hy : -x ∈ cone i := fun j => by simpa [abs_of_neg ht] using ha j
          have hy' : x ∉ cone i := fun hu => by linarith [hu i, abs_nonneg (x i)]
          simp [H,G,hx,hy,hy',hn,he]
        have hy : x ∈ cone i := fun j => by simpa [abs_of_pos ht] using ha j
        have hy' : -x ∉ cone i := by
          intro hu
          have := hu i
          simp only [Pi.neg_apply,abs_neg] at this
          linarith [abs_nonneg (x i)]
        simp [H,G,hx,hy,hy']
      have hy : x ∉ cone i := fun hu => ha fun j => (hu j).trans (le_abs_self _)
      have hy' : -x ∉ cone i := fun hu => ha fun j => by
        simpa only [Pi.neg_apply,abs_neg] using (hu j).trans (neg_le_abs (x i))
      rw [indicator_of_notMem (show x ∉ sector B i from fun hv => ha hv.2)]
      simp [H,hy,hy']
    rw [indicator_of_notMem (show x ∉ sector B i from fun hv => hx hv.1)]
    by_cases ha : x ∈ cone i <;> by_cases hb : -x ∈ cone i <;> simp [H,G,ha,hb,hx,hn]
  rw [← integral_indicator (sector_meas hB i)]
  simp_rw [eq]
  rw [integral_add hi hh,integral_neg_eq_self,← two_mul]
  exact congrArg (2 * ·) (integral_indicator (RadialGap.measurable_cone i))

theorem sector_integral (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1))
    {g : Density (m+1)} (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    (∫ x in sector K i, g x ∂Face.μ (m+1)) =
      ∫ z, alongRay K i g z ∂Face.μ m := by
  have hs := (cube_body _).compact.measurableSet.diff hK.compact.measurableSet
  have hi : Integrable ((cube (m+1) \ K).indicator g) :=
    (integrable_indicator_iff hs).mpr
      ((hg.continuousOn.integrableOn_compact (cube_body _).compact).mono_set sdiff_subset)
  rw [integral_cube_restrict (sector_meas hK i) (inter_subset_left.trans sdiff_subset),
    sector_cone hK i hg he,RadialGap.integral_cone i hi (hg.measurable.indicator hs),
    ← face_E,RadialGap.E,cube_vol,pow_succ]
  rw [setIntegral_congr_fun (g := alongRay K i g) (cube_body m).compact.measurableSet
    (fun z hz => sector_ray g hK hq i hz)]
  ring


def sectorDepth (B : Set (Space n)) (i : Fin n) := ∫ x in sector B i, 1-|x i| ∂Face.μ n

theorem sector_mass_le (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1)) :
    (Face.μ (m+1)).real (sector K i) ≤ ∫ z, profile K i z ∂Face.μ m := by
  have ht := sector_integral hK hq i (g := fun _ => 1) continuous_const (fun _ => rfl)
  rw [setIntegral_const,smul_eq_mul,mul_one] at ht
  rw [ht]
  refine Face.mono (alongRay_cont hK _ continuous_const)
    (RadialGap.profile_lipschitz hK i).choose_spec.continuous ?_
  intro z hz
  obtain ⟨hr,hr'⟩ := radius_bounds hK hq i hz
  have hh : alongRay K i (fun _ => 1) z ≤ ∫ _ in rad K i z..1, (1:ℝ) := by
    refine intervalIntegral.integral_mono_on hr'
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const ?_
    intro r h
    simp only [mul_one]
    exact pow_le_one₀ (hr.le.trans h.1) h.2
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hh
  exact hh.trans (profile_width hK hq i hz).1

theorem sector_depth_le (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1)) :
    sectorDepth K i ≤ ∫ z, (profile K i z)^2 ∂Face.μ m := by
  have hc : Continuous (fun x : Space (m+1) => 1-|x i|) := by fun_prop
  have hf := (RadialGap.profile_lipschitz hK i).choose_spec.continuous
  rw [sectorDepth,sector_integral hK hq i hc (by simp)]
  refine Face.mono (alongRay_cont hK _ hc) (hf.pow 2) ?_
  intro z hz
  obtain ⟨hr,hr'⟩ := radius_bounds hK hq i hz
  have hw := (profile_width hK hq i hz).1
  have hh : alongRay K i (fun x => 1-|x i|) z ≤ ∫ _ in rad K i z..1, profile K i z := by
    refine intervalIntegral.integral_mono_on hr'
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const ?_
    intro r h
    have hr₀ := hr.le.trans h.1
    simp only [Pi.smul_apply,smul_eq_mul,theta,Fin.insertNth_apply_same,mul_one,abs_of_nonneg hr₀]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h.2) (pow_le_one₀ hr₀ h.2)).trans
      ((sub_le_sub_left h.1 1).trans hw)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [sq]
  exact hh.trans (mul_le_mul_of_nonneg_right hw (profile_nn hK hq i hz))


end Midpoint
