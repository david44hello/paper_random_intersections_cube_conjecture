-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BoundaryMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open CubeLocal.RadialGap (theta profile rad)
namespace Midpoint
variable {m : ℕ} {K : Set (Space (m+1))}

theorem profile_face_estimate (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/40 ∧
      ∀ K : Set (Space (m+1)), Body K → K ⊆ cube (m+1) → contacts K →
      ∀ i, c * (∫ z, profile K i z * D (faceDistance z) ∂Face.μ m) ≤
        ∫ z, profile K i z * totalWeight z ∂Face.μ m := by
  obtain ⟨d,hd,hf⟩ := face_estimate m hm
  refine ⟨min d (1/40),lt_min hd (by norm_num),min_le_right _ _,?_⟩
  intro K hK hq hc i
  obtain ⟨k,hk⟩ := RadialGap.profile_lipschitz hK i
  have hh := hf (profile K i) ((RadialGap.profile_convex hK i).subset (subset_univ _)
    (cube_body m).convex) ⟨k,hk.lipschitzOnWith⟩
    (fun _ hz => profile_nn hK hq i hz) (profile_center hK hq hc i)
  rw [uniform_cube_eq] at hh
  simp_rw [mul_assoc] at hh
  unfold totalWeight
  simp_rw [D_eq]
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ?_) hh
  apply integral_nonneg_of_ae
  filter_upwards [Face.ae_cube m] with z hz
  exact mul_nonneg (profile_nn hK hq i hz) (by
    rw [← D_eq]; exact D_nonneg (face_nn hz) (face_one z))

theorem face_lower (hK : Body K) (hq : K ⊆ cube (m+1)) (i : Fin (m+1))
    {δ c t : ℝ} (hc : 0 < c) (hc' : c ≤ 1/40) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hp : loss K < (δ/2)^(m+1)/2)
    (hcost : ∀ x ∈ Icc (0:ℝ) δ, (tangentCost m+12*m)*x^2 ≤ 1/80*Q x)
    (he : c * (∫ z, profile K i z * D (faceDistance z) ∂Face.μ m) ≤
       ∫ z, profile K i z * totalWeight z ∂Face.μ m) :
    c * D t * ((∫ z, RadialGap.H (m+1) (profile K i z) ∂Face.μ m) - m*t^2) ≤
      ∫ z, rayIntegral K i z ∂Face.μ m := by
  let f := profile K i
  have hf : Continuous f := (RadialGap.profile_lipschitz hK i).choose_spec.continuous
  have hr (z : Space m) (hz : z ∈ cube m) : f z ∈ Icc (0:ℝ) δ :=
    ⟨profile_nn hK hq i hz, small_profile hK hq hδ (by linarith) hp i hz⟩
  have hh := Face.mono (RadialGap.continuous_H_profile hK (zero_interior hK) i (m+1))
    hf (fun _ hz => H_le_profile hK hq i hz)
  have hl := layer_cutoff ht ht' hf (fun z hz => ⟨(hr z hz).1,by linarith [(hr z hz).2]⟩)
  have hm : (∫ z, 1/40 * Q (f z) + f z * totalWeight z ∂Face.μ m) ≤
      ∫ z, rayIntegral K i z ∂Face.μ m := by
    refine Face.mono (by fun_prop) (rayIntegral_cont hK i) ?_
    intro z hz
    obtain ⟨hr₁,hr₂⟩ := radius_bounds hK hq i hz
    obtain ⟨hw,hw'⟩ := profile_width hK hq i hz
    exact ray_gain i hz hr₁.le hr₂ ((hr z hz).2.trans hδ') hw hw' (hcost _ (hr z hz))
  rw [integral_add (Face.int (by fun_prop)) (Face.int (by fun_prop)),integral_const_mul] at hm
  have hq₀ : 0 ≤ ∫ z, Q (f z) ∂Face.μ m := by
    apply integral_nonneg_of_ae
    filter_upwards [Face.ae_cube m] with z hz
    exact Q_nonneg (hr z hz).1 (by linarith [(hr z hz).2])
  have hd := D_nonneg ht ht'
  have h₁ := mul_le_mul_of_nonneg_left hh (mul_nonneg hc.le hd)
  have h₂ := mul_le_mul_of_nonneg_left hl hc.le
  have h₃ := mul_le_mul_of_nonneg_right hc' hq₀
  unfold f at *
  linarith

theorem M_cutoff (hm : 1 ≤ m) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∀ K : Set (Space (m+1)), Body K → K ⊆ cube (m+1) → contacts K → loss K < ε →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c * D t * (loss K - (m+1:ℝ)*m*t^2) ≤ M K := by
  obtain ⟨δ,hδ,hδ',hcost⟩ := Q_absorbs (tangentCost m + 12*m)
  obtain ⟨c,hc,hc',he⟩ := profile_face_estimate hm
  refine ⟨(δ/2)^(m+1)/2,c,by positivity,hc,?_⟩
  intro K hK hq hax hp t ht ht'
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    face_lower hK hq i hc hc' ht ht' hδ hδ' hp hcost (he K hK hq hax i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← loss_faces hK,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← M_faces hK hq] at h
  push_cast at h
  rw [mul_assoc (m+1:ℝ) (m:ℝ)]
  exact h

theorem power_log_scale {p d : ℝ} (hp : 0 < p) (hd : 1 ≤ d) :
    p^(3/2:ℝ)*Real.log (1/p) ≤ 2*d*D (Real.sqrt p/d) * p := by
  have hd' : 0 < d := by linarith
  have hr := Real.sqrt_pos.mpr hp
  have ht := div_pos hr hd'
  have ht' : Real.sqrt p/d ≤ Real.sqrt p := div_le_self hr.le hd
  have he : p^(3/2:ℝ) = Real.sqrt p*p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one hp.ne',show (1:ℝ)/2+1=3/2 by ring]
  rw [he,D,mul_sub]
  have hl := Real.log_le_log ht ht'
  rw [Real.log_sqrt hp.le] at hl
  rw [one_div,Real.log_inv]
  have h₁ : d * (Real.sqrt p / d) = Real.sqrt p := mul_div_cancel₀ _ hd'.ne'
  have h₂ : -Real.log p ≤ 2*(1-Real.log (Real.sqrt p/d)) := by linarith
  convert mul_le_mul_of_nonneg_left h₂ (mul_nonneg hr.le hp.le) using 1
  rw [show 2*d * (Real.sqrt p/d) = 2*Real.sqrt p by linarith,
    show 2*d * (Real.sqrt p/d * Real.log (Real.sqrt p/d)) =
      2*Real.sqrt p*Real.log (Real.sqrt p/d) by rw [← mul_assoc]; congr 1; linarith]
  ring

theorem local_M (hm : 1 ≤ m) :
    ∃ ε k : ℝ, 0 < ε ∧ 0 < k ∧ ∀ K : Set (Space (m+1)), Body K →
      K ⊆ cube (m+1) → contacts K → 0 < loss K → loss K < ε →
        k * loss K^(3/2:ℝ) * Real.log (1/loss K) ≤ M K := by
  obtain ⟨ε,c,hε,hc,h⟩ := M_cutoff hm
  let d := 2*(m+1:ℝ)
  have hd : 1 ≤ d := by unfold d; linarith
  have hd' : 0 < d := by linarith
  refine ⟨ε,c/(4*d),hε,by positivity,?_⟩
  intro K hK hq hax hp hp'
  let p := loss K
  let t := Real.sqrt p/d
  have hp₀ : 0 < p := hp
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := (div_le_self (Real.sqrt_nonneg p) hd).trans
    (Real.sqrt_le_one.mpr (loss_lt_one hK).le)
  have h₁ : (m+1:ℝ)*m*t^2 ≤ p/2 := by
    rw [show t^2 = p/d^2 by unfold t; rw [div_pow,Real.sq_sqrt hp₀.le],
      ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    unfold d
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m+1:ℝ)*(m+2:ℝ) by positivity) hp₀.le]
  refine le_trans ?_ (h K hK hq hax hp' t ht ht')
  have h₂ := power_log_scale hp₀ hd
  have h₃ := mul_le_mul_of_nonneg_left (show p/2 ≤ p - (m+1:ℝ)*m*t^2 by linarith)
    (mul_nonneg hc.le (D_nonneg ht ht'))
  refine le_trans ?_ h₃
  rw [mul_assoc (c/(4*d))]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ c/(4*d))).trans_eq ?_
  unfold t
  field_simp
  ring

end Midpoint
