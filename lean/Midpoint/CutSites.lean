-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.SparseLeading

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b : ℕ} (F : Cuts n m)

def Cuts.edge (e : Fin m) := Finset.univ.map (F.idx e)
def Cuts.link (i : Fin n) := Finset.univ.filter fun e => i ∈ F.edge e
def Cuts.star (i : Fin n) := insert i ((F.link i).biUnion F.edge)
def Cuts.ball (i : Fin n) := (F.star i).biUnion F.star
def Cuts.zone (e : Fin m) := (F.edge e).biUnion F.ball

theorem Cuts.mem_edge (e : Fin m) (i : Fin n) :
    i ∈ F.edge e ↔ i ∈ range (F.idx e) := by simp [edge,Set.mem_range]

theorem Cuts.mem_link (i : Fin n) (e : Fin m) :
    e ∈ F.link i ↔ i ∈ F.edge e := by simp [link]

theorem Cuts.center_star (i : Fin n) : i ∈ F.star i := Finset.mem_insert_self _ _

theorem Cuts.edge_star {i : Fin n} {e : Fin m} (hi : i ∈ F.edge e) :
    F.edge e ⊆ F.star i := fun _ hj => Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨e,(F.mem_link i e).mpr hi,hj⟩)

theorem Cuts.star_symm {i j : Fin n} (h : i ∈ F.star j) : j ∈ F.star i := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact F.center_star _
  obtain ⟨e,he,hi⟩ := Finset.mem_biUnion.mp h
  exact F.edge_star hi ((F.mem_link _ _).mp he)

theorem Cuts.star_ball (i : Fin n) : F.star i ⊆ F.ball i := fun _ hj =>
  Finset.mem_biUnion.mpr ⟨i,F.center_star i,hj⟩

theorem Cuts.ball_symm {i j : Fin n} (h : i ∈ F.ball j) : j ∈ F.ball i := by
  obtain ⟨a,ha,hi⟩ := Finset.mem_biUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨a,F.star_symm hi,F.star_symm ha⟩

theorem Cuts.ball_zone {i : Fin n} {e : Fin m} (hi : i ∈ F.edge e) :
    F.ball i ⊆ F.zone e := fun _ hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩

theorem Cuts.edge_zone (e : Fin m) : F.edge e ⊆ F.zone e := fun i hi =>
  F.ball_zone hi (F.star_ball i (F.center_star i))

def Cuts.bad (e : Fin m) : Set (Space n) := {x | (fun j => x (F.idx e j)) ∉ F.region e}
def Cuts.active (i : Fin n) := ⋃ e ∈ F.link i, F.bad e
def Cuts.peak (i : Fin n) := F.active i ∩ {x | ∀ j ∈ F.ball i, |x j| ≤ |x i|}
def Cuts.rest (e : Fin m) := F.bad e \ ⋃ i ∈ F.edge e, F.peak i

theorem Cuts.active_uses (i : Fin n) : Uses (F.star i) (F.active i) := by
  intro x y he
  have h (e) (he' : e ∈ F.link i) :
      (fun j => x (F.idx e j)) = fun j => y (F.idx e j) :=
    funext fun j => he _ (F.edge_star ((F.mem_link _ _).mp he')
      ((F.mem_edge _ _).mpr ⟨j,rfl⟩))
  simp only [active,mem_iUnion,bad,mem_ofPred_eq]
  exact ⟨fun ⟨e,he',hx⟩ => ⟨e,he',h e he' ▸ hx⟩,fun ⟨e,he',hy⟩ => ⟨e,he',(h e he').symm ▸ hy⟩⟩

theorem Cuts.peak_uses (i : Fin n) : Uses (F.ball i) (F.peak i) := by
  intro x y he
  have ht := F.active_uses i x y fun j hj => he j (F.star_ball i hj)
  simp only [peak,mem_inter_iff,ht,mem_ofPred_eq,he i (F.star_ball i (F.center_star i))]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]

theorem Cuts.rest_uses (e : Fin m) : Uses (F.zone e) (F.rest e) := by
  intro x y he
  have ht : (fun j => x (F.idx e j)) = fun j => y (F.idx e j) :=
    funext fun j => he _ (F.edge_zone e ((F.mem_edge _ _).mpr ⟨j,rfl⟩))
  simp only [rest,Set.mem_sdiff,bad,mem_ofPred_eq,ht,mem_iUnion]
  exact and_congr_right fun _ => not_congr (exists_congr fun i => exists_congr fun hi =>
    F.peak_uses i x y fun j hj => he _ (F.ball_zone hi hj))

variable {F} (h : F.sparse k b)
include h

theorem Cuts.sparse.bad_meas (e : Fin m) : MeasurableSet (F.bad e) :=
  ((h.1 e).2.2.1.compact.measurableSet.preimage
    (show Measurable (fun x : Space n => fun j => x (F.idx e j)) by fun_prop)).compl

theorem Cuts.sparse.active_meas (i : Fin n) : MeasurableSet (F.active i) :=
  MeasurableSet.biUnion (F.link i).countable_toSet fun e _ => h.bad_meas e

theorem Cuts.sparse.peak_meas (i : Fin n) : MeasurableSet (F.peak i) := by
  refine (h.active_meas i).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply j).abs (measurable_pi_apply i).abs

theorem Cuts.sparse.rest_meas (e : Fin m) : MeasurableSet (F.rest e) :=
  (h.bad_meas e).diff (MeasurableSet.biUnion (F.edge e).countable_toSet fun i _ => h.peak_meas i)

def Cuts.sparse.events (h : F.sparse k b) : EventList n (Fin n ⊕ Fin m) where
  site := Sum.elim F.ball F.zone
  fail := Sum.elim F.peak F.rest
  measurable := Sum.rec h.peak_meas h.rest_meas
  uses := Sum.rec F.peak_uses F.rest_uses

theorem Cuts.sparse.same_body : h.events.body = F.body := by
  ext x
  refine and_congr_right fun _ => ⟨fun hx e => ?_,fun hx a _ => ?_⟩
  · by_contra he
    apply hx (.inr e) (Finset.mem_univ _)
    refine ⟨he,?_⟩
    intro hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact hx (.inl i) (Finset.mem_univ _) (mem_iUnion.mp hi).choose_spec
  cases a with
  | inl i =>
    intro hi
    obtain ⟨e,he⟩ := mem_iUnion.mp (show x ∈ F.active i from hi.1)
    exact (mem_iUnion.mp he).choose_spec (hx e)
  | inr e => exact fun he => he.1 (hx e)

theorem Cuts.sparse.size_le (e : Fin m) : (F.edge e).card ≤ k := by
  simpa [Cuts.edge] using (h.1 e).2.1

theorem Cuts.sparse.link_le (i : Fin n) : (F.link i).card ≤ b := by
  have he : {e : Fin m | i ∈ range (F.idx e)} = ↑(F.link i) := by
    ext; simp [F.mem_link,F.mem_edge]
  simpa only [he,Set.ncard_coe_finset] using h.2 i

theorem Cuts.sparse.star_le (i : Fin n) : (F.star i).card ≤ b*k+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_bound _ _ h.size_le).trans (Nat.mul_le_mul_right _ (h.link_le i))) _)

theorem Cuts.sparse.ball_le (i : Fin n) : (F.ball i).card ≤ (b*k+1)^2 := by
  rw [sq]
  exact (card_union_bound _ _ h.star_le).trans (Nat.mul_le_mul_right _ (h.star_le i))

theorem Cuts.sparse.zone_le (e : Fin m) : (F.zone e).card ≤ k*(b*k+1)^2 :=
  (card_union_bound _ _ h.ball_le).trans (Nat.mul_le_mul_right _ (h.size_le e))

theorem Cuts.sparse.degree :
    Degree h.events ((k+1)*(b*k+1)^2) ((b*k+1)^2*(b+1)) := by
  constructor
  · rintro (i|e)
    · exact (h.ball_le i).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (h.zone_le e).trans (Nat.mul_le_mul_right _ (by omega))
  intro i
  have he : h.events.through i ⊆ (F.ball i).disjSum ((F.ball i).biUnion F.link) := by
    rintro (j|e) he
    · exact Finset.inl_mem_disjSum.mpr (F.ball_symm ((h.events.mem_through _ _).mp he))
    obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp
      (show i ∈ F.zone e from (h.events.mem_through _ _).mp he)
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_biUnion.mpr
      ⟨j,F.ball_symm hi,(F.mem_link _ _).mpr hj⟩)
  refine (Finset.card_le_card he).trans ?_
  rw [Finset.card_disjSum,mul_add,mul_one,add_comm]
  exact Nat.add_le_add ((card_union_bound _ _ h.link_le).trans
    (Nat.mul_le_mul_right _ (h.ball_le i))) (h.ball_le i)

end Midpoint
