-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Algebra.Order.Chebyshev
public import Midpoint.QuartileCost

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {t : Space n}

def widthLoss (t : Space n) : ℝ := ∑ i, (1-t i)

def deviation (K : Set (Space n)) (t : Space n) (x : Space n) :=
  ∑ i, |B K i x - t i|

theorem widthLoss_nonneg (ht : QuartileBox K t) : 0 ≤ widthLoss t :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (ht.range i).2

theorem deviation_nonneg (K : Set (Space n)) (t x : Space n) : 0 ≤ deviation K t x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem deviation_meas (hK : Inside K) (t : Space n) : Measurable (deviation K t) :=
  Finset.measurable_fun_sum _ fun i _ => ((B_meas hK.body i).sub measurable_const).abs

theorem deviation_L2 (hK : Inside K) (t : Space n)
    {ν : Measure (Space n)} [IsFiniteMeasure ν] : MemLp (deviation K t) 2 ν := by
  exact memLp_finsetSum (f := fun i x => |B K i x - t i|) Finset.univ fun i _ =>
    ((B_L2 hK (ν := ν) i).sub (memLp_const (t i))).norm

theorem V_nonneg (K : Set (Space n)) : 0 ≤ V K :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem deviation_sq_bound (hK : Inside K) (ht : QuartileBox K t) :
    (∫ x, (deviation K t x)^2 ∂uniform K) ≤ (n:ℝ) * (9 * V K) := by
  have := uniform_prob hK.body
  have hi (i : Fin n) : Integrable (fun x => (B K i x - t i)^2) (uniform K) :=
    ((B_L2 hK i).sub (memLp_const _)).integrable_sq
  calc
    _ ≤ ∫ x, (n:ℝ) * ∑ i, (B K i x - t i)^2 ∂uniform K := by
      refine integral_mono (deviation_L2 hK t).integrable_sq
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) ?_
      intro x
      simpa [deviation,sq_abs] using sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun i => |B K i x - t i|)
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i),V,Finset.mul_sum _ _ (9:ℝ)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ht.sq i) (by positivity)

theorem mean_deviation (hK : Inside K) (ht : QuartileBox K t) :
    (∫ x, deviation K t x ∂uniform K) ≤ 3 * Real.sqrt (n * V K) := by
  have := uniform_prob hK.body
  have h := (mean_sq_le (deviation_L2 hK t)).trans (deviation_sq_bound hK ht)
  have hv := V_nonneg K
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith

theorem outside_cost (hK : Inside K) (i : Fin n) (t : Space n) :
    Integrable (fun x => 1 - retention K i x) (Face.μ n) ∧
    Integrable (fun x => |B K i x - t i|) (Face.μ n) := by
  rw [retention_inside hK]
  have hi := (B_L2 hK (ν := Face.μ n) i).integrable one_le_two
  exact ⟨(integrable_const _).sub hi,(hi.sub (integrable_const _)).abs⟩

theorem loss_le_widthLoss (hK : Inside K) (ht : QuartileBox K t) :
    loss K ≤ widthLoss t + 3 * Real.sqrt (n * V K) := by
  have := uniform_prob hK.body
  have h := resampling_charge hK.body.compact.measurableSet
  rw [mass_loss hK.body hK.sub,sub_sub_cancel] at h
  have hd := sub_pos.mpr (loss_lt_one hK.body)
  apply (mul_le_mul_iff_right₀ hd).mp
  refine h.trans ?_
  rw [← integral_finsetSum _ (fun i _ => (outside_cost hK i t).1.integrableOn)]
  calc
    _ ≤ ∫ x in K, widthLoss t + deviation K t x ∂Face.μ n := by
      refine integral_mono (integrable_finsetSum _ (fun i _ => (outside_cost hK i t).1.integrableOn))
        ((integrable_const _).add ((deviation_L2 hK t).integrable one_le_two)) ?_
      intro x
      change (∑ i, (1 - retention K i x)) ≤ widthLoss t + deviation K t x
      rw [widthLoss,deviation,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [retention_inside hK]
      linarith [neg_le_abs (B K i x - t i)]
    _ ≤ _ := by
      rw [int_on_body hK.body hK.sub,integral_add (integrable_const _)
        ((deviation_L2 hK t).integrable one_le_two),integral_const,probReal_univ,one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (mean_deviation hK ht) _) hd.le

end Midpoint
