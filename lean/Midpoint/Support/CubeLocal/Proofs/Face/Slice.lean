-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Base

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

def ray (x d : Space n) (t : ℝ) := x + t • d

theorem dray (x d : Space n) (t : ℝ) : HasDerivAt (ray x d) d t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const d).const_add x)

theorem along {f : Density n} {x d : Space n} {t : ℝ}
    (h : DifferentiableAt ℝ f (ray x d t)) :
    HasDerivAt (fun u => f (ray x d u)) (fderiv ℝ f (ray x d t) d) t :=
  h.hasFDerivAt.comp_hasDerivAt t (dray x d t)

@[simp] theorem ray_i {x : Space n} {i : Fin n} (hi : x i = 0) (t : ℝ) :
    ray x (e i) t i = t := by simp [ray, e, hi]

theorem ray_mem {x : Space n} {i : Fin n} (hx : x ∈ cube n) (hi : x i = 0)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ray x (e i) t ∈ cube n := by
  have h (j : Fin n) : ray x (e i) t j ∈ Icc (-1 : ℝ) 1 := by
    by_cases he : j = i
    · subst j; rwa [ray_i hi]
    simpa [ray, e, he] using (show x j ∈ Icc (-1 : ℝ) 1 from ⟨hx.1 j, hx.2 j⟩)
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem slice (i : Fin n) {F : Density n} (h : Continuous F)
    (hs : ∀ x ∈ cube n, x i = 0 → 0 ≤ ∫ t in (-1 : ℝ)..1, F (ray x (e i) t)) :
    0 ≤ ∫ x, F x ∂μ n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marginal) i).symm
    have hI := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 (int h)
    rw [μ, ← hp.integral_comp']
    refine le_trans ?_ (integral_prod_symm _ hI).symm.le
    apply integral_nonneg_of_ae
    simp only [Function.comp_apply]
    filter_upwards [ae_cube n] with y hy
    let x : Space (n+1) := i.insertNth 0 y
    have hi : x i = 0 := by simp [x]
    have hx : x ∈ cube (n+1) := by
      have hb (j : Fin (n+1)) : x j ∈ Icc (-1 : ℝ) 1 := by
        revert j
        refine i.forall_iff_succAbove.mpr ⟨by norm_num [hi], fun k => ?_⟩
        simpa [x] using (show y k ∈ Icc (-1 : ℝ) 1 from ⟨hy.1 k, hy.2 k⟩)
      exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩
    have hr (t : ℝ) : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t,y) =
        ray x (e i) t := by
      ext j
      revert j
      refine i.forall_iff_succAbove.mpr ⟨?_, fun k => ?_⟩
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, ray_i hi]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, ray, x, e,
          Fin.succAbove_ne]
    simp only [hr, marginal, integral_smul_measure, smul_eq_mul]
    have h0 := hs x hx hi
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc] at h0
    exact mul_nonneg ENNReal.toReal_nonneg h0

/-- FTC comparison with finitely many possible corners. -/
theorem sub_le_int {P F : ℝ → ℝ} (hp : Continuous P) (hf : Continuous F)
    (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, t ∉ s → ∃ d, HasDerivAt P d t ∧ d ≤ F t) :
    P b - P a ≤ ∫ t in a..b, F t := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    choose d hdd hle using fun t ht => hd t ht (Finset.notMem_empty _)
    let g := fun t => if h : t ∈ Ioo a b then d t h else 0
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := g)
      hab hp.continuousOn _ (hf.continuousOn.integrableOn_compact isCompact_Icc)
    · intro t ht; simpa only [g, dite_eq_left ht] using hle t ht
    · intro t ht; simpa only [g, dite_eq_left ht] using (hdd t ht).hasDerivWithinAt (s := Ioi t)
  | @insert c s _ ih =>
    by_cases hc : c ∈ Ioo a b
    · have hl := ih hc.1.le fun t ht h => hd t ⟨ht.1, ht.2.trans hc.2⟩
        (by simp [ht.2.ne, h])
      have hr := ih hc.2.le fun t ht h => hd t ⟨hc.1.trans ht.1, ht.2⟩
        (by simp [ht.1.ne', h])
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a c) (hf.intervalIntegrable c b)]
      linarith
    · exact ih hab fun t ht h => hd t ht
        (by simp [show t ≠ c by rintro rfl; contradiction, h])

end Face
end CubeLocal
