-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorIntegral
public import Midpoint.FaceLocal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open CubeLocal.RadialGap (profile rad theta)
variable {m : ℕ} {K : Set (Space (m+1))}

def sparseRate (p : ℝ) := p^(3/2:ℝ)*L p

theorem rate_sqrt {p : ℝ} (hp : 0 ≤ p) : sparseRate p = Real.sqrt p * D p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,sparseRate,L]
  rw [sparseRate,D_eq,← mul_assoc,Real.sqrt_eq_rpow,← Real.rpow_add_one h.ne',
    show (1:ℝ)/2+1=3/2 by ring]

theorem rate_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ sparseRate p := by
  rw [rate_sqrt hp]; exact mul_nonneg (Real.sqrt_nonneg _) (D_nonneg hp hp')

theorem rate_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    sparseRate x ≤ sparseRate y := by
  rw [rate_sqrt hx,rate_sqrt (hx.trans hxy)]
  exact mul_le_mul (Real.sqrt_le_sqrt hxy) (D_mono hx hxy hy)
    (D_nonneg hx (hxy.trans hy)) (Real.sqrt_nonneg _)

theorem rate_scale {p d : ℝ} (hp : 0 ≤ p) (hd : 1 ≤ d) :
    sparseRate p ≤ 2*d*D (Real.sqrt p/d)*p := by
  rw [rate_sqrt hp]
  rcases hp.eq_or_lt with he|he
  · simp [← he]
  have hd' : 0 < d := by linarith
  have hr := Real.sqrt_pos.mpr he
  have hl := Real.log_le_log (div_pos hr hd') (div_le_self hr.le hd)
  rw [Real.log_sqrt hp] at hl
  have ha : 1 - Real.log p ≤ 2 * (1-Real.log (Real.sqrt p/d)) := by linarith
  unfold D
  field_simp
  exact ha

theorem rate_layer (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ sparseRate p ≤ 8*(m+1:ℝ) * (D t * (p-m*t^2)) := by
  let d := 2*(m+1:ℝ)
  have hd : 1 ≤ d := by unfold d; linarith
  have hd' : 0 < d := by linarith
  let t := Real.sqrt p/d
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_self (Real.sqrt_nonneg p) hd).trans (Real.sqrt_le_one.mpr hp')
  refine ⟨t,ht,ht',?_⟩
  have h₁ : (m:ℝ)*t^2 ≤ p/2 := by
    rw [show t^2 = p/d^2 by unfold t; rw [div_pow,Real.sq_sqrt hp],
      ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold d
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 4*m^2+6*m+4) hp]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd'.le (D_nonneg ht ht'))
  have hh : sparseRate p ≤ 2*d*D t*p := rate_scale hp hd
  unfold d at h₂ hh
  linarith only [h₂,hh]

theorem face_all_dim (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/40 ∧
      ∀ K : Set (Space (m+1)), Body K → K ⊆ cube (m+1) → contacts K →
      ∀ i, c * (∫ z, profile K i z * D (faceDistance z) ∂Face.μ m) ≤
        ∫ z, profile K i z * totalWeight z ∂Face.μ m := by
  rcases m with _|m
  · refine ⟨1/40,by norm_num,le_rfl,?_⟩
    intro K hK hq hc i
    have hz (z : Space 0) : profile K i z = 0 := by
      rw [Subsingleton.elim z 0,profile_center hK hq hc i]
    simp [hz]
  exact profile_face_estimate (by omega)

theorem sector_weight (m : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K : Set (Space (m+1)), Body K → K ⊆ cube (m+1) → contacts K → loss K < ε →
      ∀ i, c*sparseRate ((Face.μ (m+1)).real (sector K i)) + C * sectorDepth K i ≤
        ∫ x in sector K i, totalWeight x ∂Face.μ (m+1) := by
  obtain ⟨δ,hδ,hδ',hcost⟩ := Q_absorbs (C+tangentCost m+12*m)
  obtain ⟨c,hc,hc',he⟩ := face_all_dim m
  refine ⟨(δ/2)^(m+1)/2,c/2/(8*(m+1:ℝ)),by positivity,by positivity,?_⟩
  intro K hK hq hax hp i
  let f := profile K i
  have hf : Continuous f := (RadialGap.profile_lipschitz hK i).choose_spec.continuous
  have hr (z : Space m) (hz : z ∈ cube m) : f z ∈ Icc (0:ℝ) δ :=
    ⟨profile_nn hK hq i hz, small_profile hK hq hδ (by linarith) hp i hz⟩
  let p := (Face.μ (m+1)).real (sector K i)
  obtain ⟨t,ht,ht',hl⟩ := rate_layer m (p := p) measureReal_nonneg measureReal_le_one
  have hm : (∫ z, C * (f z)^2 + (c/2 * Q (f z) + f z * totalWeight z) ∂Face.μ m) ≤
      ∫ z, alongRay K i totalWeight z ∂Face.μ m := by
    refine Face.mono (by fun_prop) (alongRay_cont hK i totalWeight_cont) ?_
    intro z hz
    obtain ⟨hr₁,hr₂⟩ := radius_bounds hK hq i hz
    obtain ⟨hw,hw'⟩ := profile_width hK hq i hz
    have ha := hcost _ (hr z hz)
    have htc : 0 ≤ tangentCost m + 12*m := by unfold tangentCost; positivity
    have hsq := sq_nonneg (f z)
    have hqf := Q_nonneg (hr z hz).1 (by linarith [(hr z hz).2])
    refine le_trans ?_ (ray_gain i hz hr₁.le hr₂ ((hr z hz).2.trans hδ') hw hw'
      (by linarith only [ha,mul_nonneg hC hsq]))
    unfold f at *
    linarith only [ha,mul_nonneg htc hsq,mul_le_mul_of_nonneg_right hc' hqf]
  rw [integral_add (Face.int (by fun_prop)) (Face.int (by fun_prop)),integral_const_mul,
    integral_add (Face.int (by fun_prop)) (Face.int (by fun_prop)),integral_const_mul] at hm
  rw [sector_integral hK hq i totalWeight_cont (by simp [totalWeight,weight_even])]
  have htD := D_nonneg ht ht'
  have hv := layer_cutoff ht ht' hf (fun z hz => ⟨(hr z hz).1,by linarith [(hr z hz).2]⟩)
  have hd : 0 ≤ ∫ z, f z * D (faceDistance z) ∂Face.μ m := by
    apply integral_nonneg_of_ae
    filter_upwards [Face.ae_cube m] with z hz
    exact mul_nonneg (hr z hz).1 (D_nonneg (face_nn hz) (face_one z))
  have htm := mul_le_mul_of_nonneg_left (sector_mass_le hK hq i) htD
  have hq' := mul_le_mul_of_nonneg_left (sector_depth_le hK hq i) hC
  have hs : c/2/(8*(m+1:ℝ)) * sparseRate p ≤ c/2 * (D t * (p-m*t^2)) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl (half_pos hc).le]
  unfold f p at *
  linarith only [hm,hq',hs,he K hK hq hax i,mul_nonneg hc.le hd,
    mul_le_mul_of_nonneg_left hv hc.le,mul_le_mul_of_nonneg_left htm hc.le]

end Midpoint
