-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Truncate
public import Midpoint.Support.CubeLocal.Proofs.Face.Cheeger

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

open Band
variable {s : Finset ℝ} {F G : Space n → ℝ}

/-- Integrate truncations using a finite mesh. Bands have disjoint open
supports of their derivatives. The mesh error is at most h in the mean. -/
theorem positive (hc : Continuous F) (hi : Integrable G (μ n))
    (hd : Controlled s F G) (hm : Center (fun _ => 1) F) :
    (∫ x, max 0 (F x) ∂μ n) ≤ 5 * ∫ x, posCost F G x ∂μ n := by
  apply le_of_forall_pos_le_add
  intro h hp
  obtain ⟨M,_,hM⟩ := bounded_abs hc
  obtain ⟨N,hN⟩ := exists_nat_gt (M/h)
  have hn := (div_lt_iff₀ hp).mp hN
  let b := ramp h h
  let U := fun j : ℕ => fun x => ramp h (F x - (j:ℝ)*h)
  let V := fun j : ℕ => fun x => speed h (F x - (j:ℝ)*h) * G x
  have hu (j) : Continuous (U j) := by unfold U; fun_prop
  have hv (j) : Integrable (V j) (μ n) := hi.bdd_mul
    (f := fun x => speed h (F x - (j:ℝ)*h)) (c := 1)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sn _ _)]; exact su _ _)
  have hb : 0 < b := lt_of_lt_of_le (by positivity) (height hp)
  have hstep (j) : (∫ x, U j x ^ 2 ∂μ n) ≤ 23/5 * b * ∫ x, V j x ∂μ n :=
    truncation (s := s) (hu j) (hv j) hb (fun x _ => range_bound hp _)
      (hd.band h (j*h)) (hm.band hc hp (by positivity))
  have hh := Finset.sum_le_sum (s := Finset.range N) fun j _ => hstep j
  rw [← Finset.mul_sum, ← integral_finsetSum (f := fun j x => U j x ^ 2) _
    (fun j _ => int ((hu j).pow 2)), ← integral_finsetSum _ (fun j _ => hv j)] at hh
  have hcost := integral_mono_ae (integrable_finsetSum _ (fun j _ => hv j)) (int_cost hc hi) (by
    filter_upwards [hd.nonneg] with x hx
    change (∑ j ∈ Finset.range N, V j x) ≤ _
    unfold V posCost
    rw [← Finset.sum_mul, Set.indicator]
    have hs := mul_le_mul_of_nonneg_right (sum_speed hp N (F x)) hx
    simpa [ite_mul] using hs)
  have hp0 : 0 ≤ ∫ x, posCost F G x ∂μ n := by
    apply integral_nonneg_of_ae
    filter_upwards [hd.nonneg] with x hx
    unfold posCost; rw [indicator]; split <;> first | exact hx | exact le_rfl
  have hl := mono (F := fun x => b^2 * (max 0 (F x) - h))
    (G := fun x => h * ∑ j ∈ Finset.range N, U j x ^ 2) (by fun_prop) (by fun_prop) (by
      intro x hx
      rcases le_total (F x) 0 with h0 | h0
      · rw [max_eq_left h0]
        exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)).trans (by positivity)
      · rw [max_eq_right h0]
        exact sum_sq hp N (F x) (((le_abs_self _).trans (hM x hx)).trans hn.le))
  rw [integral_const_mul, integral_const_mul,
    integral_sub (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hl
  have hv' := hh.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hb' : 23/5 * h ≤ 5*b := by unfold b; linarith [height hp]
  rw [← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (pow_pos hb 2)
  linarith only [hl, mul_le_mul_of_nonneg_left hv' hp.le,
    mul_le_mul_of_nonneg_right hb' (mul_nonneg hb.le hp0)]

theorem grid (n : ℕ) : GridCheeger n := by
  intro s F G hc hi hm hd
  change Controlled s F G at hd
  have hm' : Center (fun _ => 1) (fun x => -F x) := by
    intro b
    simpa only [show ∀ x : ℝ, -x - b = -(x - -b) by intro; ring, abs_neg]
      using hm (-b)
  have hd' : Controlled s (fun x => -F x) G := by
    intro x hx
    obtain ⟨d,h1,h2⟩ := hd x hx
    refine ⟨fun j => -d j, fun j => (show HasDerivAt _ _ _ from h1 j).neg, ?_⟩
    exact (len_mono (w := d) fun i => by simp).trans h2
  have h1 := positive hc hi hd hm
  have h2 := positive hc.neg hi hd' hm'
  have h3 := integral_mono_ae ((int_cost hc hi).add (int_cost hc.neg hi)) hi (by
    filter_upwards [hd.nonneg] with x hx
    simp only [Pi.add_apply, posCost, Set.indicator, mem_ofPred_eq, Pi.neg_apply]
    split_ifs <;> linarith)
  have he (x : Space n) : |F x| = max 0 (F x) + max 0 (-F x) := by
    rcases le_total 0 (F x) with h | h
    · rw [abs_of_nonneg h,max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
    · rw [abs_of_nonpos h,max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_add]
  simp_rw [he]
  rw [integral_add (int (by fun_prop)) (int (by fun_prop))]
  simp only [Pi.add_apply] at h3
  rw [integral_add (int_cost hc hi) (int_cost hc.neg hi)] at h3
  simp only [Pi.neg_apply] at h2
  linarith

end Direct
end Face
end CubeLocal
