-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Statements
public import Midpoint.Support.CubeLocal.Proofs.BodyEq
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Covariance
public import Midpoint.Support.CubeLocal.Proofs.CubeMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem G_eq_gap (hK : Body K) : G K = gap (unif K) := by
  rw [G, gap, hK.entropy]

theorem G_linear (hK : Body K) (A : Frame n) : G (A '' K) = G K := by
  rw [G_eq_gap (hK.frame A), G_eq_gap hK, RadialGap.gap_image hK]

theorem G_parallelotope (h : parallelotope K) : G K = 0 := by
  obtain ⟨A, rfl⟩ := h
  rw [G_linear (cube_body n), G_eq_gap (cube_body n), gap_cube]

theorem loss_nonneg (h : K ⊆ cube n) : 0 ≤ loss K := by
  have hm : vol K ≤ vol (cube n) :=
    measureReal_mono h (cube_body n).compact.measure_lt_top.ne
  rw [cube_vol] at hm
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hm)

theorem loss_lt_one (h : Body K) : loss K < 1 := by
  exact sub_lt_self _ (div_pos h.vol_pos (by positivity))

theorem loss_pos (hK : Body K) (h : K ⊆ cube n) (hne : K ≠ cube n) : 0 < loss K := by
  refine lt_of_le_of_ne (loss_nonneg h) ?_
  intro hz
  have he : vol K = 2 ^ n := by
    have heq : vol K / 2 ^ n = 1 := by unfold loss at hz; linarith
    exact (div_eq_one_iff_eq (by positivity)).mp heq
  apply hne
  apply body_eq_of_null_symmdiff hK (cube_body n)
  rw [sdiff_eq_empty.mpr h, empty_union, vol,
    measureReal_sdiff h hK.compact.measurableSet (cube_body n).compact.measure_lt_top.ne]
  change vol (cube n) - vol K = 0
  rw [cube_vol, he, sub_self]

theorem cube_mem {x : Space n} : x ∈ cube n ↔ ∀ i, |x i| ≤ 1 := by
  change (∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1) ↔ _
  simp only [abs_le, forall_and]

/-- A square with four corners cut off at depth a. -/
def clipped (a : ℝ) : Set (Space 2) :=
  {x ∈ cube 2 | |x 0| + |x 1| ≤ 2 - a}

theorem clipped_body {a : ℝ} (ha : a ≤ 1) : Body (clipped a) := by
  have hc : Continuous (fun x : Space 2 => |x 0| + |x 1|) := by fun_prop
  refine ⟨(cube_body 2).compact.inter_right (isClosed_le hc (continuous_const (y := 2-a))),
    ?_, ?_, ?_⟩
  · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ b c hb hc hbc
    refine ⟨(cube_body 2).convex hx hy hb hc hbc, ?_⟩
    have H (i : Fin 2) : |(b • x + c • y) i| ≤ b * |x i| + c * |y i| := by
      simpa [abs_mul, abs_of_nonneg hb, abs_of_nonneg hc] using
        abs_add_le (b * x i) (c * y i)
    nlinarith [H 0, H 1, mul_le_mul_of_nonneg_left hx' hb,
      mul_le_mul_of_nonneg_left hy' hc, congrArg (fun t : ℝ => t * (2-a)) hbc]
  · refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine mem_of_superset (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1/2 by norm_num)) ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h (i : Fin 2) : |x i| < 1/2 := (norm_le_pi_norm x i).trans_lt hx
    exact ⟨cube_mem.mpr (fun i => by linarith [h i]), by linarith [h 0, h 1]⟩
  · rintro x ⟨hx, he⟩
    exact ⟨(cube_body 2).symm x hx, by simpa using he⟩

theorem clipped_contacts {a : ℝ} (ha : a ≤ 1) : contacts (clipped a) := by
  intro i
  refine ⟨cube_mem.mpr (fun j => ?_), ?_⟩
  · by_cases hj : j = i <;> simp [hj]
  · fin_cases i <;> norm_num [Pi.single_apply] <;> linarith

theorem clipped_unconditional (a : ℝ) : unconditional (clipped a) := by
  rintro x ⟨hx, he⟩ y h
  exact ⟨cube_mem.mpr (fun j => by rw [h]; exact cube_mem.mp hx j), by rw [h, h]; exact he⟩

theorem clipped_loss {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    0 < loss (clipped a) ∧ loss (clipped a) ≤ a := by
  constructor
  · apply loss_pos (clipped_body ha') (fun _ hx => hx.1)
    intro he
    have h : (1 : Space 2) ∈ clipped a := he.symm ▸ (cube_mem.mpr (by simp))
    have := h.2
    norm_num at this
    linarith
  · let Q : Set (Space 2) := Icc (fun _ => -(1-a/2)) (fun _ => 1-a/2)
    have sub : Q ⊆ clipped a := by
      intro x hx
      have h (i : Fin 2) : |x i| ≤ 1 - a/2 := abs_le.mpr ⟨hx.1 i, hx.2 i⟩
      exact ⟨cube_mem.mpr (fun j => by linarith [h j]), by linarith [h 0, h 1]⟩
    have hvol : vol Q = (2 - a)^2 := by
      unfold vol Q Measure.real
      rw [Real.volume_Icc_pi_toReal (by intro i; linarith)]
      norm_num
      ring
    have hm : vol Q ≤ vol (clipped a) :=
      measureReal_mono sub (clipped_body ha').compact.measure_lt_top.ne
    unfold loss
    nlinarith [sq_nonneg a]

/-- A contact body with strictly positive loss below any prescribed threshold. -/
theorem witness (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set (Space 2), Body K ∧ K ⊆ cube 2 ∧ unconditional K ∧ contacts K ∧
      0 < loss K ∧ loss K < ε ∧ 0 < (cov (unif K)).det := by
  let a := min (ε/2) 1
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := min_le_right _ _
  have hl := clipped_loss ha ha'
  exact ⟨clipped a, clipped_body ha', fun _ hx => hx.1, clipped_unconditional a,
    clipped_contacts ha', hl.1, hl.2.trans_lt ((min_le_left _ _).trans_lt (by linarith)),
    (RadialGap.cov_posDef (clipped_body ha')).det_pos⟩

end Midpoint
