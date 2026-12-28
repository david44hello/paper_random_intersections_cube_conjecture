-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LengthPenalty

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem log_tangent_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hu : y ≤ 1) :
    2 * mulLog x + x*(x-Real.sqrt y)^2 ≤ x*(Real.log y-1) + x^3/y := by
  rcases hx.eq_or_lt with hz|h
  · simp [← hz,mulLog]
  let a := Real.sqrt y
  have hp : 0 < a := Real.sqrt_pos.mpr hy
  have he : a^2 = y := Real.sq_sqrt hy.le
  have hl : Real.log y = 2*Real.log a := by rw [← he,Real.log_pow]; norm_num
  have ht := Real.log_le_sub_one_of_pos (div_pos h hp)
  rw [Real.log_div h.ne' hp.ne'] at ht
  change 2 * mulLog x + x*(x-a)^2 ≤ _
  have h₁ : x*(x-a)^2 ≤ x*(x-a)^2/y :=
    le_div_self (by positivity) hy hu
  refine (add_le_add le_rfl h₁).trans ?_
  have h₂ : x*(x-a)^2/y = x^3/y - 2*x*(x/a) + x := by
    rw [← he]
    field_simp
    ring
  rw [h₂,hl,mulLog]
  linarith only [mul_le_mul_of_nonneg_left ht hx]

def rootPivot (K : Set (Space n)) (i : Fin n) :=
  Real.sqrt (lineCube K i / (Face.μ n).real K)

theorem rootPivot_range (hK : MeasurableSet K) (i : Fin n) :
    rootPivot K i ∈ Icc (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr ?_⟩
  rcases (show 0 ≤ (Face.μ n).real K from measureReal_nonneg).eq_or_lt with hz|hp
  · simp [← hz]
  exact (div_le_one hp).mpr (lineCube_bounds hK i).2

def pivotSquare (K : Set (Space n)) (i : Fin n) (x : Space n) :=
  retention K i x * (retention K i x - rootPivot K i)^2

theorem pivotSquare_unit (hK : MeasurableSet K) (i : Fin n) : UnitTest (pivotSquare K i) := by
  have hf := line_unit hK i
  have hr := rootPivot_range hK i
  refine hf.mul ⟨(hf.meas.sub_const _).pow_const _,fun _ => sq_nonneg _,fun x => ?_⟩
  exact (sq_le_one_iff_abs_le_one _).mpr
    (abs_le.mpr ⟨by linarith [hr.2,hf.lo x],by linarith [hr.1,hf.hi x]⟩)

theorem line_jensen_gap (hK : MeasurableSet K) (i : Fin n) :
    (∫ x, pivotSquare K i x ∂Face.μ n) ≤
      (Face.μ n).real K * pivotLog K i - 2 * ∫ x, mulLog (retention K i x) ∂Face.μ n := by
  have ht := line_unit hK i
  have hi := pivotSquare_unit hK i
  rcases (show 0 ≤ (Face.μ n).real K from measureReal_nonneg).eq_or_lt with hz|hp
  · have h : (fun x => pivotSquare K i x) =ᵐ[Face.μ n] fun _ => 0 := by
      have he : retention K i =ᵐ[Face.μ n] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ ht.lo) ht.int).mp
          ((line_total hK i).trans hz.symm)
      filter_upwards [he] with x hx; simp [pivotSquare,hx]
    rw [integral_congr_ae h,integral_zero]
    exact sub_nonneg.mpr (line_jensen hK i)
  let y := lineCube K i / (Face.μ n).real K
  have hy : 0 < y := div_pos ((pow_pos hp _).trans_le (lineCube_bounds hK i).1) hp
  have hu : y ≤ 1 := (div_le_one hp).mpr (lineCube_bounds hK i).2
  have h : (∫ x, 2 * mulLog (retention K i x) + pivotSquare K i x ∂Face.μ n) ≤
      ∫ x, retention K i x * (Real.log y-1) + retention K i x ^ 3 / y ∂Face.μ n :=
    integral_mono ((ht.log_int.const_mul _).add hi.int)
      ((ht.int.mul_const _).add ((ht.natpow 3).int.div_const _))
      (fun x => log_tangent_gap (ht.lo x) hy hu)
  rw [integral_add (ht.log_int.const_mul _) hi.int,integral_const_mul,
    integral_add (ht.int.mul_const _) ((ht.natpow 3).int.div_const _),integral_mul_const,
    integral_div,line_total hK] at h
  have he : lineCube K i / y = (Face.μ n).real K := (div_eq_iff hy.ne').mpr (by
    unfold y; field_simp)
  change _ ≤ _ + lineCube K i/y at h
  rw [he] at h
  change _ ≤ _ * Real.log y - _
  linarith only [h]

theorem near_pair_width {b c δ t : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : b ∈ Icc (1-δ) 1) (hc : c ∈ Icc (1-δ) 1) (ht : t ∈ Icc (1/2) (1-2*δ)) :
    pairProb b c t = (b+c-2*t)/(2*(1-t)) ∧ 1/2 ≤ pairProb b c t := by
  have h₀ : 0 ≤ t := by linarith [ht.1]
  have h₁ : t < 1 := by linarith [ht.2]
  have h₂ : |t| < 1 := by rwa [abs_of_nonneg h₀]
  have he : upperEnd t b c - lowerEnd t b c = b+c-2*t := by
    rcases le_total b c with h|h
    · rw [width_formula h,abs_of_nonneg h₀,min_eq_right (by linarith [hb.1,hc.2,ht.1])]
    rw [width_swap,width_formula h,abs_of_nonneg h₀,min_eq_right (by linarith [hb.2,hc.1,ht.1])]
    ring
  rw [pairProb,pairTest_measure h₂ hb.2 hc.2,he,abs_of_nonneg h₀,
    max_eq_left (by linarith [hb.1,hc.1,ht.2])]
  exact ⟨rfl,(le_div_iff₀ (by linarith)).mpr (by linarith [hb.1,hc.1,ht.2])⟩

theorem near_pair_gain {b c δ t : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hb : b ∈ Icc (1-δ) 1) (hc : c ∈ Icc (1-δ) 1) (ht : t ∈ Icc (1/2) (1-2*δ)) (a : ℝ) :
    (b+c-(2*t+2*(1-t)*a))^2/(8*(1-t)^2) ≤
      pairProb b c t * (pairProb b c t - a)^2 := by
  obtain ⟨he,hl⟩ := near_pair_width hd hd' hb hc ht
  have hp : 0 < 1-t := by linarith [ht.2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  exact le_of_eq (by rw [he]; field_simp; ring)

def pivotGainAt (K : Set (Space n)) (i : Fin n) (s : Space n) :=
  fiberPivot K i s - 2*rateLog K i s

theorem pivotGainAt_lower (hK : Body K) (i : Fin n) (s : Space n) :
    (∫ z, pivotSquare (insideFiber K s) i z ∂Face.μ n) ≤ pivotGainAt K i s := by
  have hh := line_jensen_gap (insideFiber_meas hK s) i
  rw [insideFiber_mass] at hh
  exact hh

theorem pivotGainAt_nonneg (hK : Body K) (i : Fin n) (s : Space n) :
    0 ≤ pivotGainAt K i s :=
  (integral_nonneg (pivotSquare_unit (insideFiber_meas hK s) i).lo).trans
    (pivotGainAt_lower hK i s)

theorem pivotGainAt_int (hK : Body K) (i : Fin n) :
    Integrable (pivotGainAt K i) (centers n) ∧
    (∫ s, pivotGainAt K i s ∂centers n) = varianceGain K i := by
  have hi : Integrable (rateLog K i) (centers n) := (log_section (lineRate_test hK i)).2
  refine ⟨(fiberPivot_int hK i).sub (hi.const_mul _),?_⟩
  unfold pivotGainAt
  rw [integral_sub (fiberPivot_int hK i) (hi.const_mul _),integral_const_mul]
  rfl

end Midpoint
