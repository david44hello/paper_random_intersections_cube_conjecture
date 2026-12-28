-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.EdgeWeight
public import Midpoint.Contacts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ}

def cut (i j : Fin n) (a : ℝ) := {x ∈ cube n | |x i + x j| ≤ 2 - a}

def hole (i j : Fin n) (a : ℝ) := cube n \ cut i j a

def pairMean (i j : Fin n) (x : Space n) := (x i+x j)/2

theorem pairMean_law (i j : Fin n) (hij : i ≠ j) :
    MeasurePreserving (pairMean i j) (Face.μ n) triangular := by
  have h : MeasurePreserving (fun p : ℝ × ℝ => (p.1+p.2)/2)
      (Face.marginal.prod Face.marginal) triangular := by
    refine ⟨by fun_prop,?_⟩
    rw [← endpointPair_preserving.map_eq,Measure.map_map (by fun_prop) endpointPair_cont.measurable,
      show (fun p : ℝ × ℝ => (p.1+p.2)/2) ∘ endpointPair = Prod.fst by
        ext p; simp [endpointPair]]
    exact measurePreserving_fst.map_eq
  have he : MeasurePreserving (fun p : Space n × ℝ => (p.1 i,p.2))
      ((Face.μ n).prod Face.marginal) (Face.marginal.prod Face.marginal) :=
    (measurePreserving_eval (fun _ => Face.marginal) i).prod (MeasurePreserving.id _)
  have hm : Measurable (pairMean i j) := by unfold pairMean; fun_prop
  refine ⟨hm,?_⟩
  have hr : MeasurePreserving (fun p : Space n × ℝ => Function.update p.1 j p.2)
      ((Face.μ n).prod Face.marginal) (Face.μ n) := refresh_preserving j
  rw [← hr.map_eq,Measure.map_map hm hr.measurable]
  simpa [Function.comp_def,pairMean,hij] using (h.comp he).map_eq

theorem cut_body (i j : Fin n) {a : ℝ} (ha : a ≤ 1/2) : Body (cut i j a) := by
  have h : Continuous (fun x : Space n => |x i + x j|) := by fun_prop
  refine ⟨(cube_body n).compact.inter_right (isClosed_le h continuous_const),?_,?_,?_⟩
  · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ b c hb hc hbc
    refine ⟨(cube_body n).convex hx hy hb hc hbc,?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [show b*x i+c*y i+(b*x j+c*y j) = b*(x i+x j)+c*(y i+y j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx' hb)
      (mul_le_mul_of_nonneg_left hy' hc)).trans_eq (by rw [← add_mul,hbc,one_mul])
  · refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)) ?_
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    have h' (k : Fin n) : |x k| < 1/2 := (norm_le_pi_norm x k).trans_lt hx
    exact ⟨cube_mem.mpr fun k => by linarith [h' k],
      (abs_add_le _ _).trans (by linarith [h' i,h' j])⟩
  · rintro x ⟨hx,hx'⟩
    exact ⟨(cube_body n).symm _ hx,by simpa only [Pi.neg_apply,← neg_add,abs_neg] using hx'⟩

theorem cut_sub (i j : Fin n) (a : ℝ) : cut i j a ⊆ cube n := fun _ h => h.1

theorem hole_meas (i j : Fin n) (a : ℝ) : MeasurableSet (hole i j a) :=
  (cube_body n).compact.measurableSet.diff ((cube_body n).compact.measurableSet.inter
    (measurableSet_le (by fun_prop : Measurable (fun x : Space n => |x i+x j|)) measurable_const))

theorem hole_ae (i j : Fin n) (a : ℝ) : hole i j a =ᵐ[Face.μ n]
    (pairMean i j ⁻¹' {s | 1-a/2 < |s|}) := by
  filter_upwards [Face.ae_cube n] with x hx
  change (x ∈ cube n ∧ ¬ (x ∈ cube n ∧ |x i+x j| ≤ 2-a)) ↔ 1-a/2 < |(x i+x j)/2|
  rw [and_iff_right hx,and_iff_right hx,not_le,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> intro h <;> linarith

theorem triangular_tail {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in {s | b < |s|}, g (1-|s|) ∂triangular) = 2 * ∫ u in (0:ℝ)..(1-b), u*g u := by
  let E : Set ℝ := {s | b < |s|}
  have hm : MeasurableSet E := measurableSet_lt measurable_const measurable_id.abs
  let f := fun s : ℝ => E.indicator (fun y => (1-|y|)*g (1-|y|)) s
  have hi : IntervalIntegrable f volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact ((show Continuous (fun y : ℝ => (1-|y|)*g (1-|y|)) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).indicator hm
  have he : ∀ x ∈ Ioo (0:ℝ) 1, f (-x) = f x := by
    intro x _
    simp [f,E,indicator]
  rw [← integral_indicator hm,triangular,integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have ht : (∫ x in (0:ℝ)..1, f x) = ∫ u in (0:ℝ)..(1-b), u*g u := by
    have h := intervalIntegral.integral_comp_sub_left (a := b) (b := 1)
      (fun u : ℝ => u*g u) 1
    rw [sub_self,intervalIntegral.integral_of_le hb'] at h
    rw [← h,intervalIntegral.integral_of_le zero_le_one]
    have hf : EqOn f ((Ioc b 1).indicator (fun x => (1-x)*g (1-x))) (Ioc 0 1) := by
      intro x hx
      simp [f,E,indicator,hx.2,abs_of_pos hx.1]
    rw [setIntegral_congr_fun measurableSet_Ioc hf, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc_left hb)]
  rw [← ht,← even_integral zero_le_one hi he,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem hx,ENNReal.toReal_ofReal (sub_nonneg.mpr (abs_le.mpr hx)),smul_eq_mul]
    by_cases hh : x ∈ E <;> simp [f,hh]
  have hh : ¬ |x| ≤ 1 := fun h => hx (abs_le.mp h)
  simp [hx,ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_ge hh))]

theorem hole_integral (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in hole i j a, g (1-|pairMean i j x|) ∂Face.μ n) =
      2 * ∫ u in (0:ℝ)..(a/2), u*g u := by
  let S : Set ℝ := {s | 1-a/2 < |s|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_id.abs
  have hp := pairMean_law i j hij
  have hm : Measurable (S.indicator (fun s => g (1-|s|))) :=
    (hg.measurable.comp (by fun_prop)).indicator hS
  rw [Measure.restrict_congr_set (hole_ae i j a),← integral_indicator (hS.preimage hp.measurable)]
  have he := transfer hp hm
  rw [integral_indicator hS,triangular_tail (by linarith) (by linarith) hg,sub_sub_cancel] at he
  exact he

theorem cut_loss (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    loss (cut i j a) = a^2/4 := by
  have h := hole_integral i j hij ha ha' (g := fun _ => 1) continuous_const
  simp only [setIntegral_const,smul_eq_mul,mul_one,integral_id] at h
  rw [← mass_hole (cut_body i j ha') (cut_sub i j a)]
  change (Face.μ n).real (hole i j a) = _
  rw [h]; ring

theorem hole_depth (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (∫ x in hole i j a, 2-|x i+x j| ∂Face.μ n) = a^3/6 := by
  have h := hole_integral i j hij ha ha' (g := fun u => 2*u) (by fun_prop)
  have he (x : Space n) : 2*(1-|pairMean i j x|) = 2-|x i+x j| := by
    rw [pairMean,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    ring
  simp_rw [he,show ∀ u : ℝ, u*(2*u) = 2*u^2 by intro u; ring] at h
  rw [h,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

end Midpoint
