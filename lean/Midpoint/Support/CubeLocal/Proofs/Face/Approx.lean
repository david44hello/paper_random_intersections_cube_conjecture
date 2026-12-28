-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Mollify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open scoped NNReal
variable {f g : Space n → ℝ} {δ : ℝ} {K : ℝ≥0}

theorem ae_open_cube (n : ℕ) : ∀ᵐ x ∂μ n, cube n ∈ 𝓝 x := by
  let S := univ.pi (fun _ : Fin n => Ioo (-1 : ℝ) 1)
  have ha : S =ᵐ[volume] cube n := Measure.univ_pi_Ioo_ae_eq_Icc
  have ho : IsOpen S := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hs : S ⊆ cube n := fun x hx =>
    ⟨fun i => (hx i (mem_univ _)).1.le, fun i => (hx i (mem_univ _)).2.le⟩
  rw [μ_eq]
  apply Eventually.filter_mono (Measure.ae_smul_measure_le _)
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube n) from measurableSet_Icc),
    ae_restrict_of_ae ha] with x hx he
  exact mem_of_superset (ho.mem_nhds (show x ∈ S from he.mpr hx)) hs

theorem grad_tendsto {F : ℕ → Space n → ℝ} (h : ∀ k, Smooth (F k))
    (ht : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (g y)))
    {x : Space n} (hx : DifferentiableAt ℝ g x) (i : Fin n) :
    Tendsto (fun k => grad (F k) x i) atTop (𝓝 (grad g x i)) := by
  let r := ray x (e i)
  have hr : r 0 = x := by simp [r,ray]
  have hd : HasDerivAt (fun t => g (r t)) (grad g x i) 0 := by
    have ha := along (f := g) (x := x) (d := e i) (t := 0)
      (show DifferentiableAt ℝ g (r 0) by rwa [hr])
    simpa only [r, ray, zero_smul, add_zero, grad] using! ha
  have hd' (k : ℕ) : HasDerivAt (fun t => F k (r t)) (grad (F k) x i) 0 := by
    simpa only [r, ray, zero_smul, add_zero, grad] using!
      along (f := F k) (x := x) (d := e i) (t := 0) ((h k).diff _)
  have hs (t : ℝ) : Tendsto (fun k => slope (fun u => F k (r u)) 0 t) atTop
      (𝓝 (slope (fun u => g (r u)) 0 t)) := by
    simp only [slope_def_field]
    exact ((ht _).sub (ht _)).div_const _
  obtain ⟨hl, hu⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨t,ht0,hbt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin).and (hl.eventually (lt_mem_nhds hb))).exists
    filter_upwards [(hs t).eventually (lt_mem_nhds hbt)] with k hk
    have hh := ((h k).convex_ray x (e i)).slope_le_of_hasDerivAt (mem_univ t)
      (mem_univ 0) ht0 (hd' k)
    rw [slope_comm] at hh
    exact lt_of_lt_of_le hk hh
  · intro b hb
    obtain ⟨t,ht0,hbt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hu.eventually (gt_mem_nhds hb))).exists
    filter_upwards [(hs t).eventually (gt_mem_nhds hbt)] with k hk
    exact lt_of_le_of_lt (((h k).convex_ray x (e i)).le_slope_of_hasDerivAt (mem_univ 0)
      (mem_univ t) ht0 (hd' k)) hk

structure Approx (f : Space n → ℝ) (δ : ℝ) where
  F : ℕ → Space n → ℝ
  smooth : ∀ k, Smooth (F k)
  radius : ℕ → ℝ
  osc : ∀ k, Osc (F k) (radius k)
  lim : Tendsto radius atTop (𝓝 δ)
  bdd : ∃ M, ∀ k, ∀ x ∈ cube n, |F k x| ≤ M
  conv : ∀ᵐ x ∂μ n, Tendsto (fun k => F k x) atTop (𝓝 (f x)) ∧
    ∀ i, Tendsto (fun k => grad (F k) x i) atTop (𝓝 (grad f x i))

theorem approximate (hc : ConvexOn ℝ (cube n) f) (hl : LipschitzOnWith K f (cube n))
    (ho : Osc f δ) : Nonempty (Approx f δ) := by
  obtain ⟨g,hg,hK,he⟩ := extend hc hl
  let η := fun k : ℕ => 1 / ((k:ℝ) + 1)
  have hη : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F hF hnear using fun k => mollify hg hK (show 0 < η k by unfold η; positivity)
  have hp (x) : Tendsto (fun k => F k x) atTop (𝓝 (g x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [Real.dist_eq]; exact hnear k x) hη
  refine ⟨F, hF, fun k => δ + 2 * η k, ?_, ?_, ?_, ?_⟩
  · intro k x hx y hy
    have h1 := hnear k x
    have h2 := hnear k y
    rw [he hx] at h1
    rw [he hy] at h2
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2, ho x hx y hy]
  · simpa using (tendsto_const_nhds (x := δ)).add (hη.const_mul 2)
  · obtain ⟨M,hM⟩ := (cube_body n).compact.bddAbove_image hK.continuous.abs.continuousOn
    refine ⟨M + 1, fun k x hx => ?_⟩
    have hh : η k ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < k + 1)).mpr (by simp)
    have hb : |g x| ≤ M := hM (mem_image_of_mem _ hx)
    have hh' := abs_sub_le (F k x) (g x) 0
    simp only [sub_zero] at hh'
    linarith [hnear k x]
  · have hd : ∀ᵐ x ∂μ n, DifferentiableAt ℝ g x := by
      rw [μ_eq]
      exact (ae_restrict_of_ae (hK.ae_differentiableAt (μ := volume))).filter_mono
        (Measure.ae_smul_measure_le _)
    filter_upwards [ae_open_cube n, hd] with x hx hdx
    have he' : g =ᶠ[𝓝 x] f := Eventually.mono hx fun _ hz => he hz
    rw [← he'.eq_of_nhds]
    refine ⟨hp x, fun i => ?_⟩
    simp only [grad, ← he'.fderiv_eq (𝕜 := ℝ)]
    exact grad_tendsto hF hp hdx i

end Face
end CubeLocal
