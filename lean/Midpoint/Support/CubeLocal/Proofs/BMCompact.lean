-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

private lemma mem_cube_iff {n : ℕ} {x : Space n} :
    x ∈ cube n ↔ ‖x‖ ≤ 1 := by
  rw [cube, mem_Icc, Pi.le_def, Pi.le_def,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · rintro ⟨h1, h2⟩ i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h1 i, h2 i⟩
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have hi := h i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.1
    · have hi := h i
      rw [Real.norm_eq_abs, abs_le] at hi
      exact hi.2

private lemma exists_closedBall_subset {n : ℕ} {K : Set (Space n)} (hK : Body K) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall (0 : Space n) ρ ⊆ K := by
  obtain ⟨x₀, hx₀⟩ := hK.interiorNonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine ⟨ε / 2, half_pos hε, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  have hv_lt : ‖v‖ < ε := lt_of_le_of_lt hv (half_lt_self hε)
  have h1 : x₀ + v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hv_lt
  have h2 : x₀ - v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact hv_lt
  have h3 : -(x₀ - v) ∈ K := hK.symm _ h2
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • (x₀ + v) + (1 / 2 : ℝ) • (-(x₀ - v)) ∈ K :=
    hK.convex h1 h3 hhalf hhalf hsum
  have heq : (1 / 2 : ℝ) • (x₀ + v) + (1 / 2 : ℝ) • (-(x₀ - v)) = v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rwa [heq] at hmid

private lemma exists_subset_closedBall {n : ℕ} {K : Set (Space n)} (hK : Body K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall (0 : Space n) R := by
  obtain ⟨R, hR⟩ := hK.compact.isBounded.subset_closedBall (0 : Space n)
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1),
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))⟩

private lemma feasible_nonempty {n : ℕ} {K : Set (Space n)} (hK : Body K) :
    {r | feasible K r}.Nonempty := by
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_subset hK
  obtain ⟨R, hR, hKR⟩ := exists_subset_closedBall hK
  set R' := max R ρ
  have hR' : 0 < R' := lt_of_lt_of_le hR (le_max_left R ρ)
  have hρR' : ρ ≤ R' := le_max_right R ρ
  have hKR' : K ⊆ Metric.closedBall (0 : Space n) R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R ρ))
  refine ⟨R' / ρ, (one_le_div hρ).mpr hρR', ?_⟩
  let A : Frame n :=
    { toFun := fun x => R'⁻¹ • x
      invFun := fun x => R' • x
      map_add' := fun x y => smul_add R'⁻¹ x y
      map_smul' := fun c x => smul_comm R'⁻¹ c x
      left_inv := fun x => by
        change R' • (R'⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hR'.ne', one_smul]
      right_inv := fun x => by
        change R'⁻¹ • (R' • x) = x
        rw [smul_smul, inv_mul_cancel₀ hR'.ne', one_smul] }
  refine ⟨A, ?_, ?_⟩
  · rintro y ⟨u, hu, rfl⟩
    refine ⟨ρ • u, ?_, ?_⟩
    · apply hρK
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le]
      calc ρ * ‖u‖ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (mem_cube_iff.mp hu) hρ.le
        _ = ρ := mul_one ρ
    · change R'⁻¹ • (ρ • u) = (R' / ρ)⁻¹ • u
      rw [smul_smul]
      congr 1
      rw [inv_div, div_eq_mul_inv, mul_comm]
  · rintro y ⟨x, hx, rfl⟩
    rw [mem_cube_iff]
    change ‖R'⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR'.le)]
    have hx' : ‖x‖ ≤ R' := by
      have := hKR' hx
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc R'⁻¹ * ‖x‖ ≤ R'⁻¹ * R' := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hR'.le)
      _ = 1 := inv_mul_cancel₀ hR'.ne'

private lemma space_eq_sum_single {n : ℕ} (x : Space n) :
    x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma linearMap_apply_eq_sum {n : ℕ} (f : Space n →ₗ[ℝ] Space n) (x : Space n) :
    f x = ∑ j : Fin n, x j • f (Pi.single j (1 : ℝ)) := by
  conv_lhs => rw [space_eq_sum_single x]
  rw [map_sum]
  simp only [map_smul]

private lemma tendsto_finset_sum_space {n : ℕ} (s : Finset (Fin n))
    {f : Fin n → ℕ → Space n} {a : Fin n → Space n} :
    (∀ j ∈ s, Tendsto (f j) atTop (𝓝 (a j))) →
    Tendsto (fun m => ∑ j ∈ s, f j m) atTop (𝓝 (∑ j ∈ s, a j)) := by
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  · intro j t hj ih hjt
    simp only [Finset.sum_insert hj]
    exact (hjt j (Finset.mem_insert_self j t)).add
      (ih fun i hi => hjt i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_smul {n : ℕ} {M : ℕ → Fin n → Space n} {Mstar : Fin n → Space n}
    {x : ℕ → Space n} {xstar : Space n}
    (hM : Tendsto M atTop (𝓝 Mstar)) (hx : Tendsto x atTop (𝓝 xstar)) :
    Tendsto (fun m => ∑ j : Fin n, x m j • M m j) atTop
      (𝓝 (∑ j : Fin n, xstar j • Mstar j)) := by
  exact tendsto_finset_sum_space (f := fun j m => x m j • M m j)
    (a := fun j => xstar j • Mstar j) Finset.univ fun j _ =>
    (((continuous_apply j).tendsto xstar).comp hx).smul
      (((continuous_apply j).tendsto Mstar).comp hM)

theorem bm_attained {n : ℕ} (hn : 2 ≤ n) {K : Set (Space n)} (hK : Body K) :
    feasible K (bm K) := by
  have _ := hn
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_subset hK
  set S : Set ℝ := {r | feasible K r}
  have hS_ne : S.Nonempty := feasible_nonempty hK
  have hS_bdd : BddBelow S := ⟨1, fun _ hr => hr.1⟩
  have hbm_ge : 1 ≤ bm K := le_csInf hS_ne fun _ hr => hr.1
  have hbm_pos : 0 < bm K := lt_of_lt_of_le zero_lt_one hbm_ge
  have hex : ∀ k : ℕ, ∃ r ∈ S, r < bm K + 1 / ((k : ℝ) + 1) := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (bm K) hpos)
  choose r hrS hr_lt using hex
  have hr_ge : ∀ k, bm K ≤ r k := fun k => csInf_le hS_bdd (hrS k)
  have h_const : Tendsto (fun _ : ℕ => bm K) atTop (𝓝 (bm K)) := tendsto_const_nhds
  have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_upper : Tendsto (fun k : ℕ => bm K + 1 / ((k : ℝ) + 1)) atTop (𝓝 (bm K)) := by
    simpa [add_zero] using h_const.add h0
  have hr_tend : Tendsto r atTop (𝓝 (bm K)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le h_const h_upper hr_ge (fun k => (hr_lt k).le)
  have hA_ex : ∀ k : ℕ, ∃ A : Frame n,
      dilate (r k)⁻¹ (cube n) ⊆ A '' K ∧ A '' K ⊆ cube n :=
    fun k => (hrS k).2
  choose A hA_sub hA_sup using hA_ex
  let M : ℕ → Fin n → Space n := fun k j => A k (Pi.single j (1 : ℝ))
  have hsingle : ∀ j : Fin n, ‖(Pi.single j (1 : ℝ) : Space n)‖ ≤ 1 := by
    intro j
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
    intro i
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hM_mem : ∀ k : ℕ, M k ∈ Metric.closedBall (0 : Fin n → Space n) ρ⁻¹ := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hρ.le)]
    intro j
    have hρs : ρ • (Pi.single j (1 : ℝ) : Space n) ∈ K := by
      apply hρK
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le]
      calc ρ * ‖(Pi.single j (1 : ℝ) : Space n)‖ ≤ ρ * 1 :=
            mul_le_mul_of_nonneg_left (hsingle j) hρ.le
        _ = ρ := mul_one ρ
    have hle : ρ * ‖M k j‖ ≤ 1 := by
      have hmem : A k (ρ • (Pi.single j (1 : ℝ) : Space n)) ∈ cube n :=
        hA_sup k ⟨_, hρs, rfl⟩
      rw [mem_cube_iff, map_smul, norm_smul, Real.norm_of_nonneg hρ.le] at hmem
      exact hmem
    calc ‖M k j‖ = ρ⁻¹ * (ρ * ‖M k j‖) := by rw [inv_mul_cancel_left₀ hρ.ne']
      _ ≤ ρ⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρ.le)
      _ = ρ⁻¹ := mul_one ρ⁻¹
  obtain ⟨Mstar, _, φ, hφ, hM_tend⟩ :=
    (isCompact_closedBall (0 : Fin n → Space n) ρ⁻¹).tendsto_subseq hM_mem
  let Lstar : Space n →ₗ[ℝ] Space n :=
    { toFun := fun x => ∑ j : Fin n, x j • Mstar j
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hL_sup : Lstar '' K ⊆ cube n := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_cube_iff]
    have hx_const : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
    have hlhs : Tendsto (fun m => A (φ m) x) atTop (𝓝 (Lstar x)) := by
      have h := tendsto_sum_smul hM_tend hx_const
      refine h.congr fun m => ?_
      exact (linearMap_apply_eq_sum (A (φ m)).toLinearMap x).symm
    refine le_of_tendsto hlhs.norm (Eventually.of_forall fun m => ?_)
    exact mem_cube_iff.mp (hA_sup (φ m) ⟨x, hx, rfl⟩)
  have hL_sub : dilate (bm K)⁻¹ (cube n) ⊆ Lstar '' K := by
    rintro y ⟨u, hu, rfl⟩
    have hx_ex : ∀ m : ℕ, ∃ x ∈ K, A (φ m) x = (r (φ m))⁻¹ • u := by
      intro m
      have hy : (r (φ m))⁻¹ • u ∈ dilate (r (φ m))⁻¹ (cube n) := ⟨u, hu, rfl⟩
      exact hA_sub (φ m) hy
    choose x hxK hxA using hx_ex
    obtain ⟨xstar, hxstarK, ψ, hψ, hx_tend⟩ := hK.compact.tendsto_subseq hxK
    have hM_sub : Tendsto (M ∘ (φ ∘ ψ)) atTop (𝓝 Mstar) :=
      hM_tend.comp hψ.tendsto_atTop
    have hlhs : Tendsto (fun m => A (φ (ψ m)) (x (ψ m))) atTop (𝓝 (Lstar xstar)) := by
      have h := tendsto_sum_smul hM_sub hx_tend
      refine h.congr fun m => ?_
      exact (linearMap_apply_eq_sum (A (φ (ψ m))).toLinearMap (x (ψ m))).symm
    have hr_sub : Tendsto (fun m => r (φ (ψ m))) atTop (𝓝 (bm K)) :=
      hr_tend.comp (hφ.comp hψ).tendsto_atTop
    have hrhs : Tendsto (fun m => (r (φ (ψ m)))⁻¹ • u) atTop (𝓝 ((bm K)⁻¹ • u)) :=
      (hr_sub.inv₀ hbm_pos.ne').smul tendsto_const_nhds
    have heq : Lstar xstar = (bm K)⁻¹ • u := by
      have hlhs' : Tendsto (fun m => (r (φ (ψ m)))⁻¹ • u) atTop (𝓝 (Lstar xstar)) :=
        hlhs.congr fun m => hxA (ψ m)
      exact tendsto_nhds_unique hlhs' hrhs
    exact ⟨xstar, hxstarK, heq⟩
  have hL_surj : Function.Surjective Lstar := by
    intro y
    set t : ℝ := max ‖y‖ 1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right ‖y‖ 1)
    have ht_ge : ‖y‖ ≤ t := le_max_left ‖y‖ 1
    have hu : t⁻¹ • y ∈ cube n := by
      rw [mem_cube_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
      calc t⁻¹ * ‖y‖ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left ht_ge (inv_nonneg.mpr ht_pos.le)
        _ = 1 := inv_mul_cancel₀ ht_pos.ne'
    have hy_mem : (bm K)⁻¹ • (t⁻¹ • y) ∈ dilate (bm K)⁻¹ (cube n) := ⟨t⁻¹ • y, hu, rfl⟩
    obtain ⟨x, _, hx⟩ := hL_sub hy_mem
    refine ⟨(t * bm K) • x, ?_⟩
    rw [map_smul, hx, smul_smul, smul_smul]
    have h1 : t * bm K * (bm K)⁻¹ * t⁻¹ = 1 := by
      rw [mul_assoc t (bm K) (bm K)⁻¹, mul_inv_cancel₀ hbm_pos.ne', mul_one,
        mul_inv_cancel₀ ht_pos.ne']
    rw [h1, one_smul]
  have hL_inj : Function.Injective Lstar :=
    LinearMap.injective_iff_surjective.mpr hL_surj
  let e : Space n ≃ Space n := Equiv.ofBijective Lstar ⟨hL_inj, hL_surj⟩
  let Astar : Frame n :=
    { toFun := Lstar
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := Lstar.map_add
      map_smul' := Lstar.map_smul }
  have hAstar_eq : ∀ x, Astar x = Lstar x := fun _ => rfl
  refine ⟨hbm_ge, Astar, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := hL_sub hy
    exact ⟨x, hx, (hAstar_eq x).trans hxy⟩
  · rintro y ⟨x, hx, rfl⟩
    exact hL_sup ⟨x, hx, (hAstar_eq x).symm⟩

end CubeLocal
