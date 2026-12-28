-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorWeight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b d : ℕ} {F : Cuts n m}

theorem Cuts.sparse.sum_edges (h : F.sparse k b) {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ e, ∑ i ∈ F.edge e, f i) ≤ (b:ℝ)*∑ i, f i := by
  have hr (e : Fin m) : (∑ i ∈ F.edge e, f i) =
      ∑ i, if i ∈ F.edge e then f i else 0 := by rw [← Finset.sum_filter]; simp
  simp_rw [hr]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.link_le i) (hf i)

theorem Cuts.peakMass_le (F : Cuts n m) (i : Fin n) : F.peakMass i ≤ 1 := measureReal_le_one

theorem Cuts.fraction_nn (F : Cuts n m) (e : Fin m) : 0 ≤ F.fraction e := measureReal_nonneg

theorem Cuts.fraction_le (F : Cuts n m) (e : Fin m) : F.fraction e ≤ 1 := by
  rw [← F.mass_bad]; exact measureReal_le_one

theorem rate_mul_le {x y a : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (hy' : y ≤ 1) (ha : 1 ≤ a) (h : x ≤ a*y) : sparseRate x ≤ a^2*sparseRate y := by
  rcases le_total x y with hxy|hxy
  · exact (rate_mono hx hxy hy').trans (le_mul_of_one_le_left
      (rate_nn hy hy') (one_le_pow₀ ha))
  rcases hy.eq_or_lt with hz|hp
  · rw [← hz,mul_zero] at h
    rw [le_antisymm h hx,← hz]; simp [sparseRate,L]
  have ht := hp.trans_le hxy
  have hl : L x ≤ L y := by
    rw [L,L,ite_eq_right ht.ne',ite_eq_right hp.ne',
      Real.log_div (Real.exp_pos _).ne' ht.ne',Real.log_div (Real.exp_pos _).ne' hp.ne']
    exact sub_le_sub_left (Real.log_le_log hp hxy) _
  have hh := Real.rpow_le_rpow hx h (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by linarith) hy] at hh
  have hv : a^(3/2:ℝ) ≤ a^2 :=
    (Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (3/2:ℝ) ≤ 2)).trans_eq (Real.rpow_two _)
  rw [sparseRate,sparseRate,← mul_assoc]
  exact mul_le_mul (hh.trans (mul_le_mul_of_nonneg_right hv (by positivity))) hl
    (zero_le_one.trans (L_pos ht hx')) (by positivity)

def cutH (k b : ℕ) : ℝ := (2*((k:ℝ)+1))^2 * (b+1:ℝ)
def cutU (k b : ℕ) : ℝ := 2*(cutK k b:ℝ)*b

theorem cutH_pos (k b : ℕ) : 0 < cutH k b := by unfold cutH; positivity

theorem Cuts.sparse.rate_charge (h : F.sparse k b) (e : Fin m)
    (hcharge : F.fraction e ≤ 2 * ∑ i ∈ F.edge e, F.peakMass i) :
    sparseRate (F.fraction e) ≤ (2*((k:ℝ)+1))^2 * ∑ i ∈ F.edge e, sparseRate (F.peakMass i) := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (F.edge e) F.peakMass (h.edge_nonempty e)
  have hr : F.fraction e ≤ 2*((k:ℝ)+1) * F.peakMass i := by
    rw [mul_assoc]
    refine hcharge.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (Finset.sum_le_sum (fun j hj => hm j hj)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((show ((F.edge e).card:ℝ) ≤ k by exact_mod_cast h.size_le e).trans (by linarith))
      (F.peakMass_nn i)
  exact (rate_mul_le (F.fraction_nn e) (F.fraction_le e) (F.peakMass_nn i) (F.peakMass_le i)
    (by linarith) hr).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => sparseRate (F.peakMass j)) (fun j _ => rate_nn (F.peakMass_nn j)
        (F.peakMass_le j)) hi) (by positivity))

structure CutCharges (F : Cuts n m) (k b : ℕ) : Prop where
  mass : (∑ e, F.fraction e) ≤ cutH k b*∑ i, F.peakMass i
  rate : (∑ e, sparseRate (F.fraction e)) ≤ cutH k b*∑ i, sparseRate (F.peakMass i)
  rest : (∑ e, (Face.μ n).real (F.rest e)) ≤ cutU k b*∑ i, F.peakDepth i

theorem Cuts.sparse.total_charges (h : F.sparse k b) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (ht : (cutK k b:ℝ)*δ ≤ 1/2) (hp : ∀ e, F.fraction e < δ^k/2) :
    CutCharges F k b := by
  have hh (e) := h.charges hδ hδ' ht e (hp e)
  constructor
  · have hu := Finset.sum_le_sum (s := Finset.univ) fun e _ => (hh e).2
    rw [← Finset.mul_sum] at hu
    refine (hu.trans (mul_le_mul_of_nonneg_left (h.sum_edges F.peakMass_nn)
      (by norm_num))).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun i _ => F.peakMass_nn i)
    unfold cutH
    exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) (by positivity)
      (sq_nonneg _)
  · have hu := Finset.sum_le_sum (s := Finset.univ) fun e _ => h.rate_charge e (hh e).2
    rw [← Finset.mul_sum] at hu
    have hf (i : Fin n) := rate_nn (F.peakMass_nn i) (F.peakMass_le i)
    rw [cutH,mul_assoc]
    refine hu.trans (mul_le_mul_of_nonneg_left ((h.sum_edges hf).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun i _ => hf i))) (sq_nonneg _))
  have hu := Finset.sum_le_sum (s := Finset.univ) fun e _ => (hh e).1
  rw [← Finset.mul_sum] at hu
  rw [cutU,mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (h.sum_edges F.peakDepth_nn) (by positivity))

end Midpoint
