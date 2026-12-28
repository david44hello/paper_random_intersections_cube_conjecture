-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CutSites

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b : ℕ} {F : Cuts n m}

theorem abs_ne_ae {i j : Fin n} (h : i ≠ j) : ∀ᵐ x ∂Face.μ n, |x i| ≠ |x j| := by
  have hm : (Pi.single i 1 - Pi.single j 1 : Space n) ≠ 0 := by
    intro he
    simpa [Pi.single_eq_of_ne h] using congrFun he i
  have hp : (Pi.single i 1 + Pi.single j 1 : Space n) ≠ 0 := by
    intro he
    simpa [Pi.single_eq_of_ne h] using congrFun he i
  filter_upwards [null_projection hm,null_projection hp] with x hx hy
  simp only [sub_dotProduct,add_dotProduct,single_dotProduct,one_mul] at hx hy
  intro he
  rcases abs_eq_abs.mp he with he|he
  · exact hx (by linarith)
  exact hy (by linarith)

theorem Cuts.mass_bad (F : Cuts n m) (e : Fin m) :
    (Face.μ n).real (F.bad e) = F.fraction e := by
  rw [fraction,uniform_cube_eq]
  apply measureReal_congr
  filter_upwards [Face.ae_cube n] with x hx
  simp [bad,excluded,hx]

theorem Cuts.active_bound (F : Cuts n m) (i : Fin n) :
    (Face.μ n).real (F.active i) ≤ ∑ e ∈ F.link i, F.fraction e := by
  simpa only [active,F.mass_bad] using measureReal_biUnion_finset_le (μ := Face.μ n) (F.link i) F.bad

def Cuts.major (F : Cuts n m) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun i => (Face.μ n).real (F.active i)) F.fraction

def Cuts.extra (F : Cuts n m) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 0) (fun e => (Face.μ n).real (F.rest e))

theorem Cuts.major_nn (F : Cuts n m) (a) : 0 ≤ F.major a := by
  cases a <;> exact measureReal_nonneg

theorem Cuts.extra_nn (F : Cuts n m) (a) : 0 ≤ F.extra a := by
  cases a
  · exact le_rfl
  exact measureReal_nonneg

theorem Cuts.major_le (F : Cuts n m) (a) : F.major a ≤ 1 := by
  cases a with
  | inl i => exact measureReal_le_one
  | inr e => change F.fraction e ≤ 1; rw [← F.mass_bad]; exact measureReal_le_one

theorem Cuts.sparse.major_prob (h : F.sparse k b) (a) : h.events.prob a ≤ F.major a := by
  cases a with
  | inl i => exact measureReal_mono inter_subset_left
  | inr e =>
    change (Face.μ n).real (F.rest e) ≤ F.fraction e
    rw [← F.mass_bad e]
    exact measureReal_mono sdiff_subset

theorem Cuts.sparse.peak_pair (h : F.sparse k b) {i j : Fin n} (hne : i ≠ j) :
    (Face.μ n).real (F.peak i ∩ F.peak j) ≤
      (Face.μ n).real (F.active i) * (Face.μ n).real (F.active j) := by
  by_cases hd : Disjoint (F.star i) (F.star j)
  · unfold Face.μ
    rw [← uses_independent (F.active_uses i) (F.active_uses j) hd
      (h.active_meas i) (h.active_meas j) Face.marginal]
    exact measureReal_mono (inter_subset_inter inter_subset_left inter_subset_left)
  obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp hd
  have hij : j ∈ F.ball i := Finset.mem_biUnion.mpr ⟨a,ha,F.star_symm ha'⟩
  have hz : F.peak i ∩ F.peak j =ᵐ[Face.μ n] (∅ : Set (Space n)) := by
    filter_upwards [abs_ne_ae hne] with x hx
    simp only [Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false]
    exact fun hm => hx (le_antisymm (hm.2.2 i (F.ball_symm hij)) (hm.1.2 j hij))
  rw [measureReal_congr hz,measureReal_empty]
  exact mul_nonneg measureReal_nonneg measureReal_nonneg

theorem Cuts.sparse.joint_le (h : F.sparse k b) (a d : Fin n ⊕ Fin m) (hne : d ≠ a) :
    (Face.μ n).real (h.events.fail a ∩ h.events.fail d) ≤
    F.major a * F.major d + F.extra a + F.extra d := by
  have hu := mul_nonneg (F.major_nn a) (F.major_nn d)
  have hv := F.extra_nn a
  have hw := F.extra_nn d
  rcases d with j|e
  · rcases a with i|e
    · exact (h.peak_pair (i := i) (j := j) (fun he => hne (by rw [he]))).trans
        ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hw))
    exact (measureReal_mono inter_subset_left).trans
      ((le_add_of_nonneg_left hu).trans (le_add_of_nonneg_right hw))
  exact (measureReal_mono inter_subset_right).trans (le_add_of_nonneg_left (add_nonneg hu hv))

theorem Cuts.sparse.sum_link (h : F.sparse k b) {f : Fin m → ℝ} (hf : ∀ e, 0 ≤ f e) :
    (∑ i, ∑ e ∈ F.link i, f e) ≤ (k:ℝ)*∑ e, f e := by
  simp only [Cuts.link,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.size_le e) (hf e)

theorem Cuts.sparse.major_sum (h : F.sparse k b) :
    (∑ a, F.major a ^ (3/2:ℝ)) ≤
      (((b:ℝ)+1)^2*k+1)*∑ e, F.fraction e ^ (3/2:ℝ) := by
  have he (i : Fin n) := sum_three_halves (D := (b:ℝ)+1) measureReal_nonneg
    (fun e => show 0 ≤ F.fraction e from measureReal_nonneg) (F.active_bound i)
    ((show ((F.link i).card:ℝ) ≤ b by exact_mod_cast h.link_le i).trans (by linarith)) (by simp)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [← Finset.mul_sum] at hh
  have h' := hh.trans (mul_le_mul_of_nonneg_left
    (h.sum_link (fun e => Real.rpow_nonneg (show 0 ≤ F.fraction e from measureReal_nonneg)
      (3/2:ℝ))) (sq_nonneg _))
  rw [Fintype.sum_sum_type,add_mul,one_mul,mul_assoc]
  exact add_le_add_left h' _

theorem Cuts.sparse.events_small (h : F.sparse k b) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ e, F.fraction e ≤ ε) (a) : h.events.prob a ≤ ((b:ℝ)+1)*ε := by
  apply (h.major_prob a).trans
  cases a with
  | inl i =>
    exact (F.active_bound i).trans ((sum_card_bound hp _).trans
      (mul_le_mul_of_nonneg_right
      ((show ((F.link i).card:ℝ) ≤ b by exact_mod_cast h.link_le i).trans (by linarith)) hε))
  | inr e => exact (hp e).trans (le_mul_of_one_le_left hε (by simp))


theorem Degree.pair_sum {ι : Type} [Fintype ι] [DecidableEq ι] {E : EventList n ι}
    (h : Degree E k b) {f r : ι → ℝ} (hf : ∀ a, 0 ≤ f a) (hr : ∀ a, 0 ≤ r a)
    (hle : ∀ a, f a ≤ 1) (hp : ∀ a, E.prob a ≤ f a)
    (hj : ∀ a d, d ≠ a → (Face.μ n).real (E.fail a ∩ E.fail d) ≤ f a * f d + r a + r d) :
    E.lossCost ≤ (((k*b:ℕ):ℝ)+1)*(∑ a, f a^(3/2:ℝ)) + 2*((k*b:ℕ):ℝ)*∑ a, r a := by
  have hm (a : ι) : E.pairCost a ≤ ∑ d ∈ E.adj a, (f a * f d + r a + r d) := by
    refine (Finset.sum_le_sum (s := (E.adj a).erase a)
      (fun d hd => hj a d (Finset.mem_erase.mp hd).1)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun d _ _ => add_nonneg (add_nonneg (mul_nonneg (hf a) (hf d)) (hr a)) (hr d))
  have hu := Finset.sum_le_sum (s := Finset.univ) fun a _ => hm a
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum] at hu
  rw [adj_sum E (fun a _ => r a)] at hu
  have hsq : (∑ a, f a^2) ≤ ∑ a, f a^(3/2:ℝ) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (hf _) (hle _) (by norm_num) (by norm_num)
  have ht : (∑ a, E.prob a^(3/2:ℝ)) ≤ ∑ a, f a^(3/2:ℝ) :=
    Finset.sum_le_sum fun a _ => Real.rpow_le_rpow (E.prob_nonneg a) (hp a) (by norm_num)
  unfold EventList.lossCost
  linarith only [hu,h.sum_product f,h.sum_adj hr,ht,
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) (k*b))]

def cutK (k b : ℕ) := (k+1)*(b*k+1)^2
def cutB (k b : ℕ) := (b*k+1)^2*(b+1)
def cutD (k b : ℕ) : ℝ := (cutK k b * cutB k b : ℕ)
def cutA (k b : ℕ) : ℝ := (cutD k b+1)*(((b:ℝ)+1)^2*k+1)

theorem Cuts.sparse.loss_cost (h : F.sparse k b) :
    h.events.lossCost ≤ cutA k b*(∑ e, F.fraction e^(3/2:ℝ)) +
      2*cutD k b*∑ e, (Face.μ n).real (F.rest e) := by
  have hd : Degree h.events (cutK k b) (cutB k b) := h.degree
  have hh := hd.pair_sum F.major_nn F.extra_nn F.major_le h.major_prob h.joint_le
  have he : (∑ a, F.extra a) = ∑ e, (Face.μ n).real (F.rest e) := by
    simp [Fintype.sum_sum_type,Cuts.extra]
  rw [he] at hh
  unfold cutA
  rw [mul_assoc]
  exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left h.major_sum
    (by unfold cutD; positivity : 0 ≤ cutD k b+1)) _)


end Midpoint
