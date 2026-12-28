-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DropEstimate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [DecidableEq ι] [Fintype ι] (E : EventList n ι)

def EventList.worst (e : ι) :=
  Finset.univ.sup' Finset.univ_nonempty (fun J : Finset ι => E.expense J (insert e J))

theorem EventList.worst_nonneg (e : ι) : 0 ≤ E.worst e :=
  (E.expense_nonneg (Finset.subset_insert e ∅)).trans
    (Finset.le_sup' (fun J => E.expense J (insert e J)) (Finset.mem_univ ∅))

theorem EventList.expense_le {F J T : Finset ι} (hf : F ⊆ J)
    (ht : ∀ e ∈ J, e ∉ F → e ∈ T) {D : ℝ} (hc : (T.card:ℝ) ≤ D) (hd : 1 ≤ D) :
    E.expense F J ≤ D^2 * ∑ e ∈ T, E.worst e := by
  apply (E.expense_union hf ht hc hd).trans
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (sq_nonneg _)
  exact Finset.le_sup' (fun J => E.expense J (insert e J)) (Finset.mem_univ F)

variable {E}

theorem SparseRegime.worst_bound (h : SparseRegime E k b) (e : ι)
    {D η : ℝ} (hd : 1 ≤ D) (hD : ((k*b:ℕ):ℝ) ≤ D) (he : 0 < η) :
    E.worst e ≤ 4*(4+4/η)*E.rawMoment e + 4*η*D^2 * ∑ f ∈ E.adj e, E.worst f := by
  refine Finset.sup'_le _ _ fun J _ => ?_
  have hc : ((E.adj e).card:ℝ) ≤ D := le_trans (by exact_mod_cast h.toDegree.adj e) hD
  have hu : E.expense (E.remote (E.site e) J) J ≤ D^2 * ∑ f ∈ E.adj e, E.worst f := by
    refine E.expense_le (Finset.filter_subset _ _) ?_ hc hd
    intro f hf hn
    exact (E.mem_adj _ _).mpr fun h => hn (Finset.mem_filter.mpr ⟨hf,h⟩)
  linarith only [h.expense_step J e he,mul_le_mul_of_nonneg_left hu he.le]

theorem SparseRegime.sum_worst (h : SparseRegime E k b) {D : ℝ} (hd : 1 ≤ D)
    (hD : ((k*b:ℕ):ℝ) ≤ D) :
    ∑ e, E.worst e ≤ 8*(4+32*D^3) * ∑ e, E.rawMoment e := by
  have hd' : 0 < D := by linarith
  let η := 1/(8*D^3)
  have he : 0 < η := by unfold η; positivity
  have ha := Finset.sum_le_sum (s := Finset.univ) fun e _ => h.worst_bound e hd hD he
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at ha
  have hs : ∑ e, ∑ f ∈ E.adj e, E.worst f ≤ D * ∑ e, E.worst e :=
    (h.toDegree.sum_adj E.worst_nonneg).trans (mul_le_mul_of_nonneg_right hD
      (Finset.sum_nonneg fun _ _ => E.worst_nonneg _))
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*η*D^2 by positivity)
  rw [← mul_assoc,show 4*η*D^2*D = 1/2 by unfold η; field_simp; norm_num] at hh
  rw [show 4/η = 32*D^3 by unfold η; field_simp; norm_num] at ha
  linarith only [hh,ha]

def EventList.lineExpense (E : EventList n ι) (i : Fin n) :=
  E.expense (E.off {i}) Finset.univ

omit [DecidableEq ι] in
theorem SparseRegime.line_mass (h : SparseRegime E k b) (i : Fin n) :
    E.mass (E.off {i}) ≤ 2 * E.mass Finset.univ := by
  refine h.remote_le ?_ (h.line i)
  intro e _ he
  exact (E.mem_through i e).mpr (by simpa using he)

theorem SparseRegime.sum_expense (h : SparseRegime E k b) {D : ℝ} (hd : 1 ≤ D)
    (hD : ((k*b:ℕ):ℝ) ≤ D) (hb : (b:ℝ) ≤ D) :
    ∑ i, E.lineExpense i ≤ D^2 * k * (8*(4+32*D^3)) * ∑ e, E.rawMoment e := by
  have hh (i : Fin n) : E.lineExpense i ≤ D^2 * ∑ e ∈ E.through i, E.worst e := by
    refine E.expense_le (Finset.subset_univ _) ?_ (le_trans ?_ hb) hd
    · exact fun e _ he => (E.through_or_off i e).mpr he
    · exact_mod_cast h.count i
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [← Finset.mul_sum] at hs
  refine hs.trans ?_
  rw [mul_assoc (D^2*_) _ _,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h.toDegree.sum_through E.worst_nonneg).trans
    (mul_le_mul_of_nonneg_left (h.sum_worst hd hD) (by positivity))) (sq_nonneg _)

end Midpoint
