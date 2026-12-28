-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Generators

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Metric
open scoped Topology RealInnerProductSpace
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

/-- When z is strictly inside the ball, or on its sphere with strict
one-sided support slack, the segment towards every allowed y enters the ball.
The threshold is uniform in y. -/
theorem segment_inside_ball (z : Eucl n) (hz : ‖z‖ ≤ 1) (M a : ℝ) (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, ∀ y : Eucl n, ‖y‖ ≤ M →
      (‖z‖ = 1 → ⟪y,z⟫ ≤ 1-a) → ‖(1-t) • y + t • z‖ ≤ 1 := by
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico 0 1 := Ico_mem_nhdsLT zero_lt_one
  rcases hz.lt_or_eq with h | h
  · have he : ∀ᶠ t : ℝ in 𝓝[<] 1, (1-t)*M + t*‖z‖ < 1 :=
      (show Continuous (fun t : ℝ => (1-t)*M + t*‖z‖) by fun_prop).continuousWithinAt
        (gt_mem_nhds (by simpa using h : (1-1)*M + 1*‖z‖ < 1))
    filter_upwards [ht,he] with t ht he
    intro y hy _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
      abs_of_pos (sub_pos.mpr ht.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2.le)) le_rfl).trans he.le
  · have he' : ∀ᶠ t : ℝ in 𝓝[<] 1, (1-t)*M^2 + 2*t*(1-a) - (1+t) < 0 :=
      (show Continuous (fun t : ℝ => (1-t)*M^2 + 2*t*(1-a) - (1+t)) by
        fun_prop).continuousWithinAt
        (gt_mem_nhds (by linarith : (1-1)*M^2 + 2*1*(1-a) - (1+1) < 0))
    filter_upwards [ht,he'] with t ht he'
    intro y hy hs
    have hp := sub_pos.mpr ht.2
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2)
      (sq_nonneg (1-t))
    have h2 := mul_le_mul_of_nonneg_left (hs h) (mul_nonneg (mul_nonneg
      (show (0:ℝ) ≤ 2 by norm_num) ht.1) hp.le)
    apply le_of_sq_le_sq _ zero_le_one
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_pos hp, h]
    nlinarith only [h1,h2,mul_nonpos_of_nonneg_of_nonpos hp.le he'.le]

def targetBox (A R : Eucl n ≃ₗ[ℝ] Space n) : Set (Space n) :=
  (R.symm.trans A) '' cube n

def endpoints (A R : Eucl n ≃ₗ[ℝ] Space n) (c : ℝ) : Set (Space n) :=
  range fun f => A (point R c f)

theorem box_mem_iff (A R : Eucl n ≃ₗ[ℝ] Space n) (x : Eucl n) :
    A x ∈ targetBox A R ↔ R x ∈ cube n := by
  constructor
  · rintro ⟨y,hy,h⟩
    change A (R.symm y) = A x at h
    rw [← A.injective h, R.apply_symm_apply]
    exact hy
  · intro h
    exact ⟨R x, h, by simp⟩

theorem endpoint_outer (A R : Eucl n ≃ₗ[ℝ] Space n) (v : Fin n → Eucl n)
    (ho : ∀ x, A x ∈ K → R x ∈ cube n)
    (hv : ∀ i, ‖v i‖ = 1) (hr : ∀ x i, R x i = ⟪v i,x⟫)
    {w : Eucl n} (hw : ‖w‖ = 1) :
    staysInside K (endpoints A R (firstMoment w)) (targetBox A R) := by
  intro t ht y hy
  obtain ⟨x,rfl⟩ := A.surjective y
  rw [box_mem_iff, cube_mem]
  intro i
  have hproj := point_projection R (hv i) i (fun x => hr x i)
  rw [firstMoment_eq ((hv i).trans hw.symm)] at hproj
  have hm (z) (hz : A z ∈ endpoints A R (firstMoment w)) :
      |(1-t)*R x i + t*R z i| ≤ 1 := by
    have h := hy _ hz
    rw [← map_smul, ← map_smul, ← map_add] at h
    simpa using cube_mem.mp (ho _ h) i
  have h₁ := hm (v i) ⟨fun σ => σ i, congrArg A hproj⟩
  have h₂ := hm (-v i) ⟨fun σ => !(σ i), congrArg A
    ((point_neg R _ (fun σ => σ i)).trans (congrArg Neg.neg hproj))⟩
  have hii : R (v i) i = 1 := by rw [hr,real_inner_self_eq_norm_mul_norm,hv,one_mul]
  rw [hii] at h₁
  rw [map_neg, Pi.neg_apply, hii] at h₂
  have hp := sub_pos.mpr ht.2
  rw [abs_le]
  constructor
  · exact (mul_le_mul_iff_right₀ hp).mp (by linarith [(abs_le.mp h₂).1])
  · exact (mul_le_mul_iff_right₀ hp).mp (by linarith [(abs_le.mp h₁).2])

theorem endpoint_inner (A R : Eucl n ≃ₗ[ℝ] Space n) (v : Fin n → Eucl n)
    (hi : ∀ x, ‖x‖ ≤ 1 → A x ∈ K)
    (hv : ∀ i, ‖v i‖ = 1) (hr : ∀ x i, R x i = ⟪v i,x⟫)
    {w : Eucl n} (hw : ‖w‖ = 1) :
    reaches K (endpoints A R (firstMoment w)) (targetBox A R) := by
  intro a ha ha'
  have hc := (cube_body n).compact.image R.symm.continuous_of_finiteDimensional
  obtain ⟨M,hM⟩ := hc.isBounded.exists_norm_le
  have hev := eventually_all.mpr (fun f : Pattern n → Bool =>
    segment_inside_ball (point R (firstMoment w) f) (point_norm R hw f) M a ha)
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico 0 1 from
    Ico_mem_nhdsLT zero_lt_one).and hev).exists
  refine ⟨t,ht,?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨f,rfl⟩
  let y := (1-a) • R.symm x
  have hy : ‖y‖ ≤ M := by
    have hm := hM _ (mem_image_of_mem R.symm hx)
    unfold y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-a ≤ 1)).trans hm
  have hp (i : Fin n) : |⟪y,v i⟫| ≤ 1-a := by
    rw [real_inner_comm, ← hr]
    unfold y
    rw [map_smul, R.apply_symm_apply, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (sub_pos.mpr ha')]
    exact mul_le_of_le_one_right (sub_nonneg.mpr ha'.le) (cube_mem.mp hx i)
  have hz : ‖(1-t) • y + t • point R (firstMoment w) f‖ ≤ 1 := by
    apply h f y hy
    intro he
    obtain ⟨i,hpos | hneg⟩ := point_boundary R v hv hr hw f he
    · rw [hpos]; exact (abs_le.mp (hp i)).2
    · rw [hneg,inner_neg_right]; linarith [(abs_le.mp (hp i)).1]
  simpa [y] using hi _ hz

/-- Lemma 3.2. Use the first moments of the ball in the sign chambers
of independent contact functionals to select finitely many segments. -/
theorem erosion_path : ErosionPath := by
  apply path_of_sign_sums
  intro n hn K hk
  obtain ⟨A,R,v,hi,ho,hv,hr⟩ := john_position hk
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨endpoints A R (firstMoment (v i)),targetBox A R,point_sums A R _,?_,
    ⟨R.symm.trans A,rfl⟩,endpoint_outer A R v ho hv hr (hv i),
    endpoint_inner A R v hi hv hr (hv i)⟩
  rintro _ ⟨f,rfl⟩
  exact hi _ (point_norm R (hv i) f)

/-- The reverse direction in Theorem 3.1 needs only the local theorem. -/
theorem rigidity_of_local (hl : LocalComparison) : Rigidity :=
  rigidity_of_local_path hl erosion_path

end Midpoint
