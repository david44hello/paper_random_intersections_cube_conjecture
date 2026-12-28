-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectionCharge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped ENNReal
variable {n : ℕ} {K : Set (Space n)}

theorem quadratic_interval (b : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ t in Icc (-r-b) (r-b), (t+b)^2-r^2) = -(4/3)*r^3 := by
  have hi : IntegrableOn (fun t : ℝ => (t+b)^2) (Icc (-r-b) (r-b)) :=
    (show Continuous (fun t : ℝ => (t+b)^2) by fun_prop).continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun _ : ℝ => r^2) (Icc (-r-b) (r-b)) :=
    continuousOn_const.integrableOn_Icc
  rw [integral_sub hi hj,setIntegral_const,Real.volume_real_Icc,
    max_eq_left (by linarith),smul_eq_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r-b ≤ r-b),
    intervalIntegral.integral_comp_add_right (fun u : ℝ => u^2),sub_add_cancel,sub_add_cancel,
    integral_pow]
  push_cast
  ring

theorem line_lower {A : Set ℝ} (hA : MeasurableSet A) (b : ℝ) :
    Face.marginal.real A ^ 3 ≤ 3 * ∫ t in A, (t+b)^2 ∂Face.marginal := by
  let T := A ∩ Icc (-1:ℝ) 1
  let r := Face.marginal.real A
  have hr : 0 ≤ r := measureReal_nonneg
  have hv : volume.real T = 2*r := by
    unfold T r
    rw [Face.marginal,Measure.real,Measure.real,smul_apply,Measure.restrict_apply hA,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
    ring
  let S := Icc (-r-b) (r-b)
  let F := fun t : ℝ => (t+b)^2-r^2
  have hc : Continuous F := by unfold F; fun_prop
  have ht := hA.inter (measurableSet_Icc (a := (-1:ℝ)) (b := 1))
  have hi : IntegrableOn F T := (hc.continuousOn.integrableOn_Icc).mono_set inter_subset_right
  have hj : IntegrableOn F S := hc.continuousOn.integrableOn_Icc
  have hh : (∫ t in S, F t) ≤ ∫ t in T, F t := by
    rw [← integral_indicator measurableSet_Icc,← integral_indicator ht]
    apply integral_mono ((integrable_indicator_iff (show MeasurableSet S from measurableSet_Icc)).mpr hj)
      ((integrable_indicator_iff ht).mpr hi)
    intro t
    by_cases hs : t ∈ S
    · rw [indicator_of_mem hs]
      by_cases h : t ∈ T
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h]
      unfold F
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]
    rw [indicator_of_notMem hs]
    by_cases h : t ∈ T
    · rw [indicator_of_mem h]
      unfold F
      have h' : r ≤ |t+b| := le_of_not_ge fun h' => hs
        ⟨by linarith [(abs_le.mp h').1],by linarith [(abs_le.mp h').2]⟩
      simpa using sub_nonneg.mpr (pow_le_pow_left₀ hr h' 2)
    rw [indicator_of_notMem h]
  have hi₁ : IntegrableOn (fun t : ℝ => (t+b)^2) T :=
    ((show Continuous (fun t : ℝ => (t+b)^2) by fun_prop).continuousOn.integrableOn_Icc).mono_set
      inter_subset_right
  have hi₂ : IntegrableOn (fun _ : ℝ => r^2) T :=
    (continuousOn_const.integrableOn_Icc).mono_set inter_subset_right
  unfold F S at hh
  rw [quadratic_interval b hr,integral_sub hi₁ hi₂,setIntegral_const,hv,smul_eq_mul] at hh
  change r^3 ≤ _
  rw [Face.marginal,Measure.restrict_smul,Measure.restrict_restrict hA,integral_smul_measure,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  unfold T at hh
  linarith only [hh]

def lineCube (K : Set (Space n)) (i : Fin n) :=
  ∫ x, retention K i x ^ 3 ∂Face.μ n

theorem line_unit (hK : MeasurableSet K) (i : Fin n) : UnitTest (retention K i) :=
  ⟨retention_meas hK i,fun x => (retention_range K i x).1,fun x => (retention_range K i x).2⟩

theorem line_total (hK : MeasurableSet K) (i : Fin n) :
    (∫ x, retention K i x ∂Face.μ n) = (Face.μ n).real K := by
  simpa using (average_line hK i (f := fun _ => 1) measurable_const
    (integrable_const _) (fun _ _ => rfl)).symm

theorem lineCube_bounds (hK : MeasurableSet K) (i : Fin n) :
    ((Face.μ n).real K)^3 ≤ lineCube K i ∧ lineCube K i ≤ (Face.μ n).real K := by
  have hu := line_unit hK i
  let m := (Face.μ n).real K
  have hm : 0 ≤ m := measureReal_nonneg
  constructor
  · have h : (∫ x, (3*m^2)*retention K i x - 2*m^3 ∂Face.μ n) ≤ lineCube K i := by
      refine integral_mono ((hu.int.const_mul _).sub (integrable_const _)) (hu.natpow 3).int ?_
      intro x
      change (3*m^2)*retention K i x - 2*m^3 ≤ retention K i x ^ 3
      nlinarith only [mul_nonneg (sq_nonneg (retention K i x - m))
        (show 0 ≤ retention K i x + 2*m by linarith [hu.lo x])]
    rw [integral_sub (hu.int.const_mul _) (integrable_const _),integral_const_mul,line_total hK,
      integral_const,probReal_univ,one_smul] at h
    unfold m at h
    linarith only [h]
  rw [← line_total hK i]
  refine integral_mono (hu.natpow 3).int hu.int ?_
  intro x
  exact pow_le_of_le_one (hu.lo _) (hu.hi _) (by decide : (3:ℕ) ≠ 0)

theorem lineCube_le (hK : MeasurableSet K) {u : Space n} {i : Fin n} (hu : u i = 1) :
    lineCube K i ≤ 3 * ∫ z in K, (u ⬝ᵥ z)^2 ∂Face.μ n := by
  let f := fun z : Space n => (u ⬝ᵥ z)^2
  have hc : Continuous f := by unfold f dotProduct; fun_prop
  have hm := hc.measurable.indicator hK
  have hi := (Face.int hc).indicator hK
  have hj := (refresh_preserving (μ := Face.marginal) i).integrable_comp hm.aestronglyMeasurable
  have hl := (hj.mpr hi).integral_prod_left
  change lineCube K i ≤ 3 * ∫ z in K, f z ∂Face.μ n
  rw [← integral_indicator hK,Face.μ,← refresh_integral i hm hi,← integral_const_mul]
  refine integral_mono ((line_unit hK i).natpow 3).int (hl.const_mul 3) ?_
  intro x
  have he (t : ℝ) : u ⬝ᵥ Function.update x i t = t + (u ⬝ᵥ x - x i) := by
    have hx : Function.update x i t = x + Pi.single i (t - x i) := by
      ext j; by_cases h : j=i <;> simp [h]
    rw [hx,dotProduct_add,dotProduct_single,hu]
    ring
  have hh : (fun t => K.indicator f (Function.update x i t)) =
      (lineSet K i x).indicator (fun t => (t+(u ⬝ᵥ x-x i))^2) := by
    ext t
    by_cases h : Function.update x i t ∈ K <;> simp [indicator,h,lineSet,f,he]
  have hk : MeasurableSet (lineSet K i x) := hK.preimage (measurable_update x)
  change retention K i x ^ 3 ≤ 3 * ∫ t, K.indicator f (Function.update x i t) ∂Face.marginal
  rw [hh,integral_indicator hk]
  exact line_lower hk _

end Midpoint
