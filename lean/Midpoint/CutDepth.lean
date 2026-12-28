-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.CutLaws

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b : ℕ} {F : Cuts n m}

theorem failure_depth {K : Set (Space n)} (hK : Body K) (hq : K ⊆ cube n)
    {δ : ℝ} (hδ : 0 < δ) (hp : loss K < δ^n/2) {x : Space n} (hx : x ∉ K) :
    faceDistance x ≤ δ := by
  by_contra! hh
  have hd (j : Fin n) : δ < 1 - |x j| :=
    hh.trans_le (sub_le_sub_left (norm_le_pi_norm x j) _)
  have hs : ∀ j, |x j| < 1 := fun j => by linarith [hd j]
  have hr : δ^n ≤ radiusProduct x := by
    rw [show δ^n = ∏ _ : Fin n, δ by simp]
    exact Finset.prod_le_prod₀ (fun _ _ => hδ.le) fun j _ => (hd j).le
  have he : lens K x = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    apply hx
    have ht := hK.convex hy.1 (hK.symm _ hy.2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rwa [show ((1:ℝ)/2) • (y+x) + ((1:ℝ)/2) • -(y-x) = x by module] at ht
  have h' := rejected_density_le hK hq hs
  rw [rejected,← lens_ratio hK hq hs,he] at h'
  simp [vol] at h'
  linarith

def Cuts.depth (F : Cuts n m) (e : Fin m) :=
  ∫ x in F.bad e, faceDistance (project (F.idx e) x) ∂Face.μ n

def Cuts.overflow (F : Cuts n m) (e : Fin m) (j : Fin n) :=
  F.bad e ∩ {x | ‖project (F.idx e) x‖ < |x j|}

theorem Cuts.sparse.overflow_mass (h : F.sparse k b) (e : Fin m) (j : Fin n)
    (hj : j ∉ F.edge e) : (Face.μ n).real (F.overflow e j) = F.depth e := by
  have hm : MeasurableSet (F.overflow e j) := (h.bad_meas _).inter
    (measurableSet_lt (project_cont _).norm.measurable (measurable_pi_apply _).abs)
  have ht : MeasurePreserving (fun p : Space n × ℝ => Function.update p.1 j p.2)
      ((Face.μ n).prod Face.marginal) (Face.μ n) := refresh_preserving j
  have he (x : Space n) (t : ℝ) : project (F.idx e) (Function.update x j t) = project (F.idx e) x :=
    funext fun a => Function.update_of_ne
      (show F.idx e a ≠ j from fun ha => hj ((F.mem_edge _ _).mpr ⟨a,ha⟩)) _ _
  rw [← preimage_real ht hm,← integral_section (hm.preimage ht.measurable),
    Cuts.depth,← integral_indicator (h.bad_meas e)]
  apply integral_congr_ae
  filter_upwards [Face.ae_cube n] with x hx
  let r := ‖project (F.idx e) x‖
  have hh : r ∈ Icc (0:ℝ) 1 :=
    ⟨norm_nonneg _,sub_nonneg.mp (face_nn (project_cube (F.idx e) hx))⟩
  have hev (t : ℝ) : Function.update x j t ∈ F.overflow e j ↔
      x ∈ F.bad e ∧ r < |t| := by
    change project (F.idx e) (Function.update x j t) ∉ F.region e ∧ ‖project (F.idx e) (Function.update x j t)‖ < |Function.update x j t j| ↔ _
    rw [he,Function.update_self]
    rfl
  by_cases ha : x ∈ F.bad e
  · rw [indicator_of_mem ha]
    have heq : {t | Function.update x j t ∈ F.overflow e j} = (Icc (-r) r)ᶜ := by
      ext t; simp [hev,ha,← abs_le]
    change Face.marginal.real {t | Function.update x j t ∈ F.overflow e j} = _
    rw [heq,measureReal_compl measurableSet_Icc,probReal_univ,mass_radius hh]; rfl
  rw [indicator_of_notMem ha]
  change Face.marginal.real {t | Function.update x j t ∈ F.overflow e j} = _
  simp [hev,ha]

theorem Cuts.sparse.edge_nonempty (h : F.sparse k b) (e : Fin m) : (F.edge e).Nonempty :=
  ⟨F.idx e ⟨0,(h.1 e).1⟩,(F.mem_edge _ _).mpr ⟨_,rfl⟩⟩

theorem Cuts.sparse.rest_small (h : F.sparse k b) (e : Fin m) :
    (Face.μ n).real (F.rest e) ≤ (cutK k b:ℝ)*F.depth e := by
  have hs : F.rest e ⊆ ⋃ j ∈ F.zone e \ F.edge e, F.overflow e j := by
    intro x hx
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (F.edge e) (fun l => |x l|) (h.edge_nonempty e)
    have ha : x ∈ F.active i := mem_biUnion ((F.mem_link _ _).mpr hi) hx.1
    have ht : ¬∀ j ∈ F.ball i, |x j| ≤ |x i| := fun he => hx.2 (mem_biUnion hi ⟨ha,he⟩)
    push Not at ht
    obtain ⟨j,hj,hij⟩ := ht
    have hu : j ∉ F.edge e := fun hh => hij.not_ge (hm j hh)
    refine mem_biUnion (Finset.mem_sdiff.mpr ⟨F.ball_zone hi hj,hu⟩) ⟨hx.1,lt_of_le_of_lt ?_ hij⟩
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun a =>
      hm _ ((F.mem_edge _ _).mpr ⟨a,rfl⟩)
  have hn : 0 ≤ F.depth e := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae (Face.ae_cube n)] with x hx
    exact face_nn (project_cube _ hx)
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ (F.overflow e)).trans ?_)
  rw [Finset.sum_congr rfl (g := fun _ => F.depth e)
    (fun j hj => h.overflow_mass e j (Finset.mem_sdiff.mp hj).2),Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hn
  exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans
    ((h.zone_le e).trans (Nat.mul_le_mul_right _ (Nat.le_succ k)))

def Cuts.peakMass (F : Cuts n m) (i : Fin n) := (Face.μ n).real (F.peak i)
def Cuts.peakDepth (F : Cuts n m) (i : Fin n) :=
  ∫ x in F.peak i, 1 - |x i| ∂Face.μ n

theorem Cuts.peakDepth_nn (F : Cuts n m) (i : Fin n) : 0 ≤ F.peakDepth i := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (Face.ae_cube n)] with x hx
  exact sub_nonneg.mpr (cube_mem.mp hx i)

theorem Cuts.peakMass_nn (F : Cuts n m) (i : Fin n) : 0 ≤ F.peakMass i := measureReal_nonneg


theorem Cuts.sparse.bad_small (_h : F.sparse k b) (e : Fin m) :
    F.fraction e ≤ (Face.μ n).real (F.rest e) + ∑ i ∈ F.edge e, F.peakMass i := by
  have he : F.bad e ⊆ F.rest e ∪ ⋃ i ∈ F.edge e, F.peak i := by
    intro x hx
    by_cases hi : x ∈ ⋃ i ∈ F.edge e, F.peak i
    · exact Or.inr hi
    exact Or.inl ⟨hx,hi⟩
  rw [← F.mass_bad]
  exact (measureReal_mono he (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_biUnion_finset_le _ F.peak) _))

theorem Cuts.sparse.depth_small (h : F.sparse k b) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (e : Fin m) (hp : F.fraction e < δ^k/2) :
    F.depth e ≤ δ * (Face.μ n).real (F.rest e) + ∑ i ∈ F.edge e, F.peakDepth i := by
  have he : loss (F.region e) < δ^(F.size e)/2 := by
    rw [h.loss_region]
    exact hp.trans_le (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one hδ.le hδ' (h.1 e).2.1) (by norm_num))
  let f := fun i : Fin n => (F.peak i).indicator (fun x => 1 - |x i|)
  have hi (i) : Integrable (f i) (Face.μ n) := (Face.int (by fun_prop)).indicator (h.peak_meas i)
  have hl : F.depth e ≤ ∫ x, (F.rest e).indicator (fun _ => δ) x +
      ∑ i ∈ F.edge e, f i x ∂Face.μ n := by
    rw [Cuts.depth,← integral_indicator (h.bad_meas e)]
    refine integral_mono_ae ((Face.int (by fun_prop)).indicator (h.bad_meas _))
      (((integrable_const _).indicator (h.rest_meas e)).add
        (integrable_finsetSum _ (fun i _ => hi i))) ?_
    filter_upwards [Face.ae_cube n] with x hx
    have hn (i) (_ : i ∈ F.edge e) : 0 ≤ f i x := by
      by_cases hu : x ∈ F.peak i
      · simpa [f,hu] using cube_mem.mp hx i
      simp [f,hu]
    have hr : 0 ≤ (F.rest e).indicator (fun _ => δ) x :=
      Set.indicator_nonneg (fun _ _ => hδ.le) x
    by_cases ha : x ∈ F.bad e
    · rw [indicator_of_mem ha]
      by_cases ht : x ∈ ⋃ i ∈ F.edge e, F.peak i
      · obtain ⟨i,hi'⟩ := mem_iUnion.mp ht
        obtain ⟨hei,hxi⟩ := mem_iUnion.mp hi'
        refine le_trans ?_ ((Finset.single_le_sum hn hei).trans (le_add_of_nonneg_left hr))
        unfold f
        rw [indicator_of_mem hxi]
        obtain ⟨j,rfl⟩ := (F.mem_edge _ _).mp hei
        exact sub_le_sub_left (norm_le_pi_norm (project (F.idx e) x) j) _
      rw [indicator_of_mem (show x ∈ F.rest e from ⟨ha,ht⟩)]
      exact (failure_depth (h.1 e).2.2.1 (h.1 e).2.2.2.1 hδ he
        (x := project (F.idx e) x) ha).trans (le_add_of_nonneg_right (Finset.sum_nonneg hn))
    rw [indicator_of_notMem ha]
    exact add_nonneg hr (Finset.sum_nonneg hn)
  rw [integral_add ((integrable_const _).indicator (h.rest_meas e))
    (integrable_finsetSum _ (fun i _ => hi i)),integral_indicator_const _ (h.rest_meas e),
    smul_eq_mul,mul_comm _ δ,integral_finsetSum _ (fun i _ => hi i)] at hl
  refine hl.trans_eq ?_
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => integral_indicator (h.peak_meas i))

theorem Cuts.sparse.charges (h : F.sparse k b) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (ht : (cutK k b:ℝ)*δ ≤ 1/2) (e : Fin m)
    (hp : F.fraction e < δ^k/2) :
    (Face.μ n).real (F.rest e) ≤ 2*(cutK k b:ℝ)*∑ i ∈ F.edge e, F.peakDepth i ∧
    F.fraction e ≤ 2 * ∑ i ∈ F.edge e, F.peakMass i := by
  have hr := h.rest_small e
  have hu := h.depth_small hδ hδ' e hp
  have hn : 0 ≤ (Face.μ n).real (F.rest e) := measureReal_nonneg
  have hc : 0 ≤ (cutK k b:ℝ) := by positivity
  constructor
  · linarith only [hr,mul_le_mul_of_nonneg_left hu hc,mul_le_mul_of_nonneg_right ht hn]
  have he : F.depth e ≤ δ * F.fraction e := by
    have hm : loss (F.region e) < δ^(F.size e)/2 := by
      rw [h.loss_region]
      exact hp.trans_le (div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hδ.le hδ' (h.1 e).2.1) (by norm_num))
    have hv : F.depth e ≤ ∫ _ in F.bad e, δ ∂Face.μ n :=
      setIntegral_mono_on (Face.int (by fun_prop)).integrableOn (integrable_const _)
        (h.bad_meas e) fun x hx => failure_depth (h.1 e).2.2.1 (h.1 e).2.2.2.1 hδ hm
          (x := project (F.idx e) x) hx
    rwa [setIntegral_const,smul_eq_mul,F.mass_bad,mul_comm] at hv
  have hnn : 0 ≤ F.fraction e := measureReal_nonneg
  linarith only [hr,h.bad_small e,mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_right ht hnn]


end Midpoint
