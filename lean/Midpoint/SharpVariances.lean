-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.TensorVariance
public import Midpoint.Statements

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ}

def slab (i : Fin n) (b : ℝ) : Set (Space n) := {x ∈ cube n | |x i| ≤ b}

theorem slab_one (i : Fin n) : slab i 1 = cube n :=
  Subset.antisymm (fun _ h => h.1) fun _ hx => ⟨hx,cube_mem.mp hx i⟩

theorem slab_inside (i : Fin n) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) : Inside (slab i b) := by
  refine ⟨⟨(cube_body n).compact.inter_right (isClosed_le (continuous_apply i).abs
    (continuous_const (y := b))),?_,?_,?_⟩,fun _ h => h.1,?_⟩
  · rintro x ⟨hx,hi⟩ y ⟨hy,hj⟩ a c ha hc hac
    refine ⟨(cube_body n).convex hx hy ha hc hac, ?_⟩
    change |a*x i+c*y i| ≤ b
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hi ha) (mul_le_mul_of_nonneg_left hj hc)).trans_eq
      (by rw [← add_mul,hac,one_mul])
  · refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (Metric.ball_mem_nhds _ hb.1) ?_
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    have h (j : Fin n) : |x j| < b := (norm_le_pi_norm x j).trans_lt hx
    exact ⟨cube_mem.mpr (fun j => ((h j).trans hb.2).le),(h i).le⟩
  · rintro x ⟨hx,hi⟩
    exact ⟨(cube_body n).symm _ hx,by simpa using hi⟩
  · rintro x ⟨hx,hi⟩ y hy
    exact ⟨(cube_inside n).signs x hx y hy,(hy i).trans_le hi⟩

theorem slab_B (i j : Fin n) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1)
    {x : Space n} (hx : x ∈ cube n) :
    B (slab i b) j x = if j = i then b else if |x i| ≤ b then 1 else 0 := by
  by_cases hji : j = i
  · subst j
    have he : lineSet (slab i b) i x = Icc (-b) b := by
      ext t
      constructor
      · rintro ⟨_,ht⟩
        simpa [abs_le] using ht
      · intro ht
        have ht' : |t| ≤ b := abs_le.mpr ht
        refine ⟨cube_mem.mpr (fun k => ?_),by simpa using ht'⟩
        by_cases hk : k = i
        · simpa [hk] using ht'.trans hb.2.le
        · simpa [hk] using cube_mem.mp hx k
    change volume.real (lineSet (slab i b) i x) / 2 = _
    rw [ite_eq_left rfl,he,Real.volume_real_Icc,max_eq_left (by linarith [hb.1])]
    ring
  rw [ite_eq_right hji]
  split_ifs with h
  · have he : lineSet (slab i b) j x = lineSet (cube n) j x := by
      ext t
      simp [lineSet,slab,Ne.symm hji,h]
    change volume.real (lineSet (slab i b) j x) / 2 = _
    rw [he]
    exact cube_B j hx
  · have he : lineSet (slab i b) j x = ∅ := by
      ext t
      simp [lineSet,slab,Ne.symm hji,h]
    change volume.real (lineSet (slab i b) j x) / 2 = _
    simp [he]

theorem slab_M (i : Fin n) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    M (slab i b) = 3*U b := by
  obtain ⟨hK,hq,hu⟩ := slab_inside i hb
  rw [M_eq_cost hK hq hu,Finset.sum_eq_single i]
  · have he : lineCost (slab i b) i =ᵐ[Face.μ n] fun _ => 3*U b := by
      filter_upwards [Face.ae_cube n] with x hx
      simp [lineCost,slab_B i i hb hx]
    rw [integral_congr_ae he]
    simp
  · intro j _ hj
    have he : lineCost (slab i b) j =ᵐ[Face.μ n] fun _ => 0 := by
      filter_upwards [Face.ae_cube n] with x hx
      rw [lineCost,slab_B i j hb hx,ite_eq_right hj]
      split <;> norm_num [U]
    rw [integral_congr_ae he]
    simp
  · simp

theorem slab_accept (i : Fin n) (b c : ℝ) :
    accept (slab i b) (slab i c) =ᵐ[centers n] fun s => pairProb b c (s i) := by
  filter_upwards [center_ae] with s hs
  have hm : MeasurableSet (pairTest (s i) b c) := by
    rw [pairTest_interval (hs i)]
    exact measurableSet_Icc
  have hp : MeasurePreserving (fun z : Space n => z i) (Face.μ n) Face.marginal :=
    measurePreserving_eval (fun _ => Face.marginal) i
  rw [accept,pairProb,← preimage_real hp hm,Measure.real,Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [Face.ae_cube n] with z hz
  obtain ⟨hx,hy⟩ := cube_endpoints hs hz
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨hx,h.1⟩,hy,h.2⟩⟩

theorem slab_variance (i : Fin n) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    variance (centers n) (accept (slab i b) (slab i c)) = intervalVariance b c := by
  rw [variance_congr (slab_accept i b c),← pair_variance hb hbc hc]
  exact variance_transfer (measurePreserving_eval (fun _ => triangular) i)
    (measurable_pairProb b c)

theorem simultaneous_sharp (i : Fin n) {c d : ℝ} (hc : c < 1/6) (hd : d < 2/3) :
    ∃ K : Set (Space n), Inside K ∧ 0 < M K ∧
      c * M K < variance (midLaw (cube n)) (R₁ K) ∧
      d * M K < variance (midLaw (cube n)) (R₂ K) := by
  obtain ⟨b,hb,hp,h₁,h₂⟩ := sharp_scalar hc hd
  refine ⟨slab i b,slab_inside i hb,?_⟩
  rw [slab_M i hb,midLaw_cube,variance_congr (R₁_accept _),R₂_accept]
  have he := slab_variance i hb.1.le hb.2.le le_rfl
  rw [slab_one] at he
  rw [he,slab_variance i hb.1.le le_rfl hb.2.le]
  exact ⟨by positivity,h₁,h₂⟩

/-- Theorem 7.1, including optimality of both constants in each dimension. -/
theorem sharp_variances : SharpVariances := by
  intro n hn
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun K hK hq hu => ⟨variance_R₁ ⟨hK,hq,hu⟩,variance_R₂ ⟨hK,hq,hu⟩⟩,?_,?_⟩
  · intro c hc
    obtain ⟨K,hK,hp,h,_⟩ := simultaneous_sharp i hc (d := 0) (by norm_num)
    exact ⟨K,hK.body,hK.sub,hK.signs,hp,h⟩
  · intro d hd
    obtain ⟨K,hK,hp,_,h⟩ := simultaneous_sharp i (c := 0) (by norm_num) hd
    exact ⟨K,hK.body,hK.sub,hK.signs,hp,h⟩

end Midpoint
