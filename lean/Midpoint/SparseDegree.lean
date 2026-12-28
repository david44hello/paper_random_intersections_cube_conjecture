-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SparseDeletion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {ι : Type} [Fintype ι] (E : EventList n ι) {k b : ℕ}

def EventList.through (i : Fin n) := Finset.univ.filter fun e => i ∈ E.site e

def EventList.adj (e : ι) := E.nearby (E.site e) Finset.univ

structure Degree (E : EventList n ι) (k b : ℕ) : Prop where
  size : ∀ e, (E.site e).card ≤ k
  count : ∀ i, (E.through i).card ≤ b

theorem EventList.mem_adj (e f : ι) : f ∈ E.adj e ↔ ¬ Disjoint (E.site e) (E.site f) := by
  simp [adj,nearby]

theorem EventList.adj_symm (e f : ι) : f ∈ E.adj e ↔ e ∈ E.adj f := by
  rw [E.mem_adj,E.mem_adj,disjoint_comm]

theorem EventList.mem_through (i : Fin n) (e : ι) : e ∈ E.through i ↔ i ∈ E.site e := by
  simp [through]

theorem EventList.nearby_sub (S : Finset (Fin n)) (J : Finset ι) [DecidableEq ι] :
    E.nearby S J ⊆ S.biUnion E.through := by
  intro e he
  obtain ⟨i,hi,h⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
  exact Finset.mem_biUnion.mpr ⟨i,hi,(E.mem_through i e).mpr h⟩

theorem card_union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {m : ℕ} (h : ∀ i, (f i).card ≤ m) : (s.biUnion f).card ≤ s.card*m := by
  refine (Finset.card_biUnion_le).trans ?_
  simpa using Finset.sum_le_sum (s := s) (fun i _ => h i)

variable {E}

theorem Degree.nearby (h : Degree E k b) (S : Finset (Fin n)) (J : Finset ι) :
    (E.nearby S J).card ≤ S.card*b := by
  classical
  exact (Finset.card_le_card (E.nearby_sub S J)).trans (card_union_bound S E.through h.count)

theorem Degree.adj (h : Degree E k b) (e : ι) : (E.adj e).card ≤ k*b :=
  (h.nearby (E.site e) _).trans (Nat.mul_le_mul_right _ (h.size e))

theorem sum_card_bound {α : Type} {f : α → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c)
    (s : Finset α) : ∑ i ∈ s, f i ≤ s.card * c := by
  simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := s) (fun i _ => hf i)

theorem adj_sum (E : EventList n ι) (f : ι → ι → ℝ) :
    ∑ e, ∑ j ∈ E.adj e, f e j = ∑ j, ∑ e ∈ E.adj j, f e j := by
  classical
  have he (s : Finset ι) (g : ι → ℝ) :
      ∑ x ∈ s, g x = ∑ x, if x ∈ s then g x else 0 := by rw [← Finset.sum_filter]; simp
  simp_rw [he (E.adj _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [E.adj_symm i j]

theorem Degree.sum_product (h : Degree E k b) (f : ι → ℝ) :
    ∑ e, f e * (∑ j ∈ E.adj e, f j) ≤ ((k*b:ℕ):ℝ) * ∑ e, f e ^ 2 := by
  have hi (e : ι) : ∑ _ ∈ E.adj e, f e^2 ≤ ((k*b:ℕ):ℝ) * f e^2 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.adj e) (sq_nonneg _)
  have hs : ∑ e, ∑ _ ∈ E.adj e, f e^2 ≤ ((k*b:ℕ):ℝ) * ∑ e, f e^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => hi e
  have ht : (∑ e, f e * (∑ j ∈ E.adj e, f j)) ≤
      ∑ e, ∑ j ∈ E.adj e, (f e^2+f j^2)/2 := by
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (f e-f j)]
  simp_rw [← Finset.sum_div,Finset.sum_add_distrib] at ht
  rw [adj_sum E (fun _ j => f j^2)] at ht
  linarith

theorem degree_count_sum (E : EventList n ι) (f : Fin n → ι → ℝ) :
    ∑ i, ∑ e ∈ E.through i, f i e = ∑ e, ∑ i ∈ E.site e, f i e := by
  classical
  simp only [EventList.through,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_filter]; simp

theorem Degree.sum_through (h : Degree E k b) {f : ι → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ∑ i, ∑ e ∈ E.through i, f e ≤ (k : ℝ)*∑ e, f e := by
  rw [degree_count_sum E (fun _ e => f e),Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.size e) (hf e)

theorem Degree.sum_adj (h : Degree E k b) {f : ι → ℝ} (hf : ∀ e, 0 ≤ f e) :
    ∑ e, ∑ j ∈ E.adj e, f j ≤ ((k*b:ℕ):ℝ)*∑ j, f j := by
  rw [adj_sum E (fun _ j => f j),Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.adj e) (hf e)

structure SparseRegime (E : EventList n ι) (k b : ℕ) : Prop extends Degree E k b where
  low : ∀ e, E.prob e ≤ 1/4
  touch : ∀ e, ∑ f ∈ E.adj e, E.prob f ≤ 1/8
  line : ∀ i, ∑ e ∈ E.through i, E.prob e ≤ 1/4

theorem SparseRegime.small (h : SparseRegime E k b) (J : Finset ι) : E.small J := by
  have hv : E.small Finset.univ := fun e => (h.touch e).trans (by norm_num)
  exact E.small_mono hv (Finset.subset_univ J)

theorem SparseRegime.mass (h : SparseRegime E k b) (J : Finset ι) : 0 < E.mass J :=
  E.mass_positive (h.small J) h.low

theorem Degree.regime (h : Degree E k b) {ε : ℝ} (hε : 0 ≤ ε)
    (h₁ : ε ≤ 1/4) (h₂ : ((k*b:ℕ):ℝ)*ε ≤ 1/8) (h₃ : (b:ℝ)*ε ≤ 1/4)
    (hp : ∀ e, E.prob e ≤ ε) : SparseRegime E k b := by
  refine ⟨h,fun e => (hp e).trans h₁, fun e => (sum_card_bound hp _).trans
    ((mul_le_mul_of_nonneg_right ?_ hε).trans h₂),fun i => (sum_card_bound hp _).trans
    ((mul_le_mul_of_nonneg_right ?_ hε).trans h₃)⟩
  · exact_mod_cast h.adj e
  · exact_mod_cast h.count i

end Midpoint
