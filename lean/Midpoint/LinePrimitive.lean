-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Marginals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ}

def along (f : Density n) (i : Fin n) (x : Space n) :=
  fderiv ℝ f x (Pi.single i 1)

def primitive (a : ℝ) (i : Fin n) (f : Density n) (x : Space n) :=
  ∫ t in a..x i, f (Function.update x i t)

theorem along_smooth {f : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (along f i) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem along_line {f : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n)
    (x : Space n) (t : ℝ) : HasDerivAt (fun u => f (Function.update x i u))
      (along f i (Function.update x i t)) t := by
  have hu : HasDerivAt (fun u => Function.update x i u) (Pi.single i 1) t := by
    have he : (fun u => Function.update x i u) = fun u : ℝ =>
        Function.update x i 0 + u • Pi.single i (1:ℝ) := by
      ext u j
      by_cases hj : j = i <;> simp [hj]
    rw [he]
    simpa only [one_smul] using
      (((hasDerivAt_id' t).smul_const (Pi.single i 1 : Space n)).const_add (Function.update x i 0))
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hu

theorem primitive_smooth {f : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : ℝ) (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (primitive a i f) := by
  let F := fun (x : Space n) (u : ℝ) => f (Function.update x i ((x i-a)*u+a))
  have hc : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) := by
    refine hf.comp (f := fun p : Space n × ℝ => Function.update p.1 i ((p.1 i-a)*p.2+a)) ?_
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j = i <;> simp [hj] <;> fun_prop
  have h := hc.parametric_integral (μ := volume) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    Ioc_subset_Icc_self (by finiteness)
  have he : primitive a i f = fun x => (x i-a) * ∫ u in Ioc (0:ℝ) 1, F x u := by
    ext x
    rw [← intervalIntegral.integral_of_le zero_le_one,← smul_eq_mul]
    simpa [primitive,F] using (intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (fun t => f (Function.update x i t)) (x i-a) a).symm
  rw [he]
  exact (by fun_prop : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => x i-a)).mul h

theorem primitive_along {f : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : ℝ) (i : Fin n) (x : Space n) : along (primitive a i f) i x = f x := by
  have h := along_line (primitive_smooth hf a i) i x (x i)
  rw [Function.update_eq_self] at h
  have hg : Continuous (fun t => f (Function.update x i t)) := hf.continuous.comp (by fun_prop)
  have hh := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a (x i))
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  simp only [primitive,Function.update_idem,Function.update_self] at h
  simpa only [Function.update_eq_self] using h.unique hh

end Midpoint
