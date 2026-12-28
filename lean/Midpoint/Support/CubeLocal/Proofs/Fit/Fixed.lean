-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Fit.Defs
public import Midpoint.Support.CubeLocal.Brouwer.LogRank.Brouwer.Main

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ} {K : Set (Space n)} {t : ℝ}

theorem domain_nonempty (K : Set (Space n)) (ht : 0 ≤ t) : (domain K t).Nonempty := by
  refine ⟨0, ?_, ?_⟩
  · intro i
    simp [ht]
  · intro S _ _ x
    simp

theorem domain_convex (K : Set (Space n)) (t : ℝ) : Convex ℝ (domain K t) := by
  intro A hA B hB a b ha hb hab
  constructor
  · intro i
    calc
      _ ≤ ∑ j, (a * |A i j| + b * |B i j|) := by
        apply Finset.sum_le_sum
        intro j _
        simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
          abs_add_le (a * A i j) (b * B i j)
      _ ≤ a * (32 * t) + b * (32 * t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (hA.1 i) ha)
          (mul_le_mul_of_nonneg_left (hB.1 i) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  · intro S hS hK x
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, map_add, map_smul,
      hA.2 S hS hK, hB.2 S hS hK]

theorem domain_closed (K : Set (Space n)) (t : ℝ) : IsClosed (domain K t) := by
  change IsClosed ({B : Mat n | smallRows t B} ∩ {B | respects K B})
  apply IsClosed.inter
  · unfold smallRows
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · unfold respects
    simp only [setOf_forall]
    refine isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun x => ?_
    exact isClosed_eq (S.continuous_of_finiteDimensional.comp
      (continuous_id.matrix_mulVec continuous_const)) (continuous_id.matrix_mulVec continuous_const)

theorem domain_compact (K : Set (Space n)) (ht : 0 ≤ t) : IsCompact (domain K t) := by
  refine (isCompact_closedBall (0 : Mat n) (32 * t)).of_isClosed_subset
    (domain_closed K t) ?_
  intro B hB
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Real.norm_eq_abs]
  exact le_trans (Finset.single_le_sum (f := fun l => |B i l|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (hB.1 i)

theorem continuous_mean {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {g : X → Density m} (hg : Continuous (Function.uncurry g)) :
    Continuous (fun a => mean (g a)) := by
  simp only [mean, Face.μ_eq, integral_smul_measure]
  exact (continuous_const (y := (((2 : ℝ≥0∞)⁻¹ ^ m).toReal))).smul
    (continuous_parametric_integral_of_continuous (μ := volume) hg (cube_body m).compact)

theorem theta_continuous (i : Fin (m+1)) : Continuous (theta i) := by
  apply continuous_pi
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp only [theta, Fin.insertNth_apply_same]
    exact continuous_const
  · simpa [theta] using (continuous_apply k : Continuous (fun z : Space m => z k))

theorem update_continuous {S : Set (Space (m+1))} (hg : Continuous (gauge S)) :
    Continuous (update S) := by
  letI : FirstCountableTopology (Mat (m+1)) :=
    inferInstanceAs (FirstCountableTopology (Fin (m+1) → Fin (m+1) → ℝ))
  letI : LocallyCompactSpace (Mat (m+1)) :=
    inferInstanceAs (LocallyCompactSpace (Fin (m+1) → Fin (m+1) → ℝ))
  apply continuous_matrix
  intro i j
  have hrem : Continuous (Function.uncurry (fun B => remainder S B i)) := by
    have ha : Continuous (fun p : Mat (m+1) × Space m =>
        (1 + p.1).mulVec (theta i p.2)) :=
      (continuous_const.add continuous_fst).matrix_mulVec ((theta_continuous i).comp continuous_snd)
    exact (hg.comp ha).sub ((continuous_apply i).comp ha)
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp only [update, Matrix.of_apply, Fin.insertNth_apply_same]
    exact (continuous_mean hrem).neg
  · simp only [update, Matrix.of_apply, Fin.insertNth_apply_succAbove, slope]
    apply Continuous.neg
    apply Continuous.const_mul
    apply continuous_mean
    exact ((continuous_apply k |>.comp continuous_snd).mul
      (continuous_const.sub ((continuous_apply k |>.comp continuous_snd).pow 2))).mul hrem

theorem fixed {S : Set (Space (m+1))} (ht : 0 ≤ t) (hg : Continuous (gauge S))
    (hs : ∀ B ∈ domain S t, smallRows t (update S B))
    (he : ∀ B ∈ domain S t, respects S (update S B)) :
    ∃ B ∈ domain S t, update S B = B :=
  LogRank.Brouwer.fixed_point_on (domain_compact S ht) (domain_convex S t)
    (domain_nonempty S ht) _ (update_continuous hg).continuousOn
    (fun B hB => ⟨hs B hB, he B hB⟩)

end Fit
end CubeLocal
