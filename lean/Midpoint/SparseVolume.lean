-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseDegree

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] {E : EventList n ι}

theorem SparseRegime.remote_le (h : SparseRegime E k b)
    {J : Finset ι} {S : Finset (Fin n)} {T : Finset ι}
    (ht : ∀ e ∈ J, ¬ Disjoint S (E.site e) → e ∈ T)
    (hp : (∑ f ∈ T, E.prob f) ≤ 1/4) :
    E.mass (E.remote S J) ≤ 2*E.mass J := by
  refine E.delete_le_two (h.small J) (Finset.filter_subset _ _) ?_ hp
  exact fun e he hn => ht e he fun hd => hn (Finset.mem_filter.mpr ⟨he,hd⟩)

theorem SparseRegime.remote_diff (h : SparseRegime E k b)
    {J : Finset ι} {S : Finset (Fin n)} {T : Finset ι}
    (ht : ∀ e ∈ J, ¬ Disjoint S (E.site e) → e ∈ T)
    (hp : (∑ f ∈ T, E.prob f) ≤ 1/4) :
    E.mass (E.remote S J) - E.mass J ≤ 4*(∑ f ∈ T, E.prob f)*E.mass J := by
  have hu := h.remote_le ht hp
  have hs : 0 ≤ ∑ f ∈ T, E.prob f := Finset.sum_nonneg fun f _ => E.prob_nonneg f
  have he := E.delete_bound (h.small J) (F := E.remote S J) (T := T)
    (Finset.filter_subset _ _) (fun e he hn => ht e he fun hd => hn (Finset.mem_filter.mpr ⟨he,hd⟩))
  linarith only [he,mul_le_mul_of_nonneg_left hu hs]

theorem SparseRegime.failure_refined (h : SparseRegime E k b) (J : Finset ι) (e : ι) :
    (Face.μ n).real (E.fail e ∩ E.pass J) ≤
      (E.prob e + 4*E.prob e*(∑ f ∈ E.adj e, E.prob f))*E.mass J := by
  have he := h.remote_diff (J := J) (S := E.site e)
    (fun f _ hx => (E.mem_adj e f).mpr hx) ((h.touch e).trans (by norm_num))
  have ha : E.fail e ∩ E.pass J ⊆ E.fail e ∩ E.pass (E.remote (E.site e) J) :=
    fun _ hx => ⟨hx.1,E.antitone (Finset.filter_subset _ _) hx.2⟩
  refine le_trans (measureReal_mono ha) ?_
  rw [E.free (E.uses e) (E.measurable e)]
  change E.prob e * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left he (E.prob_nonneg e)]

def logCharge (E : EventList n ι) (e : ι) :=
  E.prob e + 4*(E.prob e)^2 + 4*E.prob e*(∑ f ∈ E.adj e, E.prob f)

theorem SparseRegime.log_step [DecidableEq ι] (h : SparseRegime E k b)
    (J : Finset ι) (e : ι) :
    -Real.log (E.mass (insert e J)) ≤ -Real.log (E.mass J) + logCharge E e := by
  have hp := h.mass J
  have hj := h.mass (insert e J)
  have he : E.mass J - E.mass (insert e J) = (Face.μ n).real (E.fail e ∩ E.pass J) := by
    rw [EventList.mass,EventList.mass,← measureReal_sdiff (E.antitone (Finset.subset_insert _ _)) (E.pass_meas _),
      E.pass_insert,show E.pass J \ (E.pass J \ E.fail e) = E.fail e ∩ E.pass J by
        ext; simp; tauto]
  let x := E.mass (insert e J) / E.mass J
  have h₀ : 0 ≤ 1-x :=
    sub_nonneg.mpr ((div_le_one hp).mpr (E.mass_anti (Finset.subset_insert _ _)))
  have hr : 1-x = (Face.μ n).real (E.fail e ∩ E.pass J) / E.mass J := by
    rw [← he, sub_div, div_self hp.ne']
  have h₁ : 1-x ≤ 2*E.prob e := by
    rw [hr,div_le_iff₀ hp]
    exact E.failure_le (h.small J) e
  have h₂ : 1-x ≤ E.prob e + 4*E.prob e*(∑ f ∈ E.adj e, E.prob f) := by
    rw [hr,div_le_iff₀ hp]
    exact h.failure_refined J e
  have hl := (abs_le.mp (log_distance (x := x) (by linarith [h.low e]) (by linarith))).1
  have hh : Real.log x = Real.log (E.mass (insert e J)) - Real.log (E.mass J) :=
    Real.log_div hj.ne' hp.ne'
  unfold logCharge
  linarith only [hl,hh,h₂,pow_le_pow_left₀ h₀ h₁ 2]

theorem SparseRegime.log_bound (h : SparseRegime E k b) :
    -Real.log (E.mass Finset.univ) ≤ (∑ e, E.prob e) +
      (4 + 4*((k*b:ℕ):ℝ)) * ∑ e, E.prob e ^ 2 := by
  classical
  have hb (J : Finset ι) : -Real.log (E.mass J) ≤ ∑ e ∈ J, logCharge E e := by
    induction J using Finset.induction_on with
    | empty => simp [E.mass_empty]
    | @insert e J he ih =>
      rw [Finset.sum_insert he,add_comm]
      exact (h.log_step J e).trans (add_le_add ih le_rfl)
  have ht := hb Finset.univ
  simp only [logCharge,Finset.sum_add_distrib, mul_assoc,← Finset.mul_sum] at ht
  linarith only [ht,h.toDegree.sum_product E.prob]

end Midpoint
