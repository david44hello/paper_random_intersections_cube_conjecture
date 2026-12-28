-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseBias

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] {E : EventList n ι}

theorem EventList.same_mass (E : EventList n ι) (hK : Body E.body) :
    E.mass Finset.univ = 1-loss E.body :=
  E.body_mass.symm.trans (mass_loss hK E.body_sub)

theorem SparseRegime.mean_bound (h : SparseRegime E k b) (hn : 0 < n) (hK : Body E.body) :
    let d := E.mass Finset.univ
    d^2 * meanG E.body ≤ (∫ s, fiberScore E.body s ∂centers n) +
      2*(mulLog (d^2) + (1-d^2)) + 48000808*d^2*(∑ i, E.lineExpense i) := by
  intro d
  let R := E.chance Finset.univ
  have hr := E.chance_unit Finset.univ
  have ht : Integrable (fun s => mulLog (R s)) (centers n) := hr.log_int
  have hv := hr.compl.int (μ := centers n)
  have hh : Integrable (fun s => mulLog (R s) + (1-R s)) (centers n) := ht.add hv
  have hf := (fiberScore_avg hK).1
  obtain ⟨hg,he⟩ := weightedG_avg hn hK E.body_sub
  rw [← E.same_mass hK] at he
  have hx : Integrable (fun s => fiberScore E.body s + 2 * (mulLog (R s) + (1-R s)))
      (centers n) := hf.add (hh.const_mul _)
  have hj := integrable_finsetSum Finset.univ (fun i _ => E.sectionError_int i)
  have hu : (∫ s, weightedG E.body s ∂centers n) ≤
      (∫ s, fiberScore E.body s + 2*(mulLog (R s) + (1-R s)) +
        12000200*(∑ i, E.sectionError i s) ∂centers n) :=
    integral_mono_ae hg (hx.add (hj.const_mul _)) (E.bound_point hK)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => h.sectionError_bound i
  rw [← Finset.mul_sum] at h₁
  have h₂ := h.entropy_cost
  simp only [logMoment,add_zero] at h₂
  have hi : Integrable R (centers n) := hr.int
  rw [he,integral_add hx (hj.const_mul _),integral_add hf (hh.const_mul _),
    integral_const_mul,integral_const_mul,integral_add ht hv,
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun i _ => E.sectionError_int i)] at hu
  unfold R at hu
  rw [E.chance_total] at hu
  unfold d
  linarith only [hu,h₁,h₂]

theorem SparseRegime.deficit_estimate (h : SparseRegime E k b) (hn : 0 < n) (hK : Body E.body) :
    2*M E.body/E.mass Finset.univ -
      (128*b*k*(∑ e, E.prob e^2) + 48000808*(∑ i, E.lineExpense i)) ≤ deficit E.body := by
  have hd := h.mass Finset.univ
  have ha := h.mean_bound hn hK
  dsimp only at ha
  rw [(fiberScore_avg hK).2,centered_failure hK E.body_sub, mulLog,Real.log_pow,
    ← E.same_mass hK] at ha
  push_cast at ha
  have hm := weighted_identity hK E.body_sub
  rw [← E.same_mass hK] at hm
  have hp : 0 < (Face.μ n).real E.body := E.body_mass.symm ▸ hd
  have hb := mul_nonneg hd.le (delta_nonneg (event_pos hp))
  have hh : loss E.body = 1-E.mass Finset.univ := by rw [E.same_mass hK,sub_sub_cancel]
  rw [hh] at ha hm
  rw [deficit]
  apply (mul_le_mul_iff_right₀ (pow_pos hd 2)).mp
  have he : E.mass Finset.univ^2*(2*M E.body/E.mass Finset.univ) =
      2*(E.mass Finset.univ)*M E.body := by field_simp
  linarith only [ha,(abs_le.mp (h.centered_error hK)).1,he,
    mul_le_mul_of_nonneg_left hm.le hd.le,mul_le_mul_of_nonneg_left hm.ge hd.le,
    mul_nonneg hd.le hb]

end Midpoint
