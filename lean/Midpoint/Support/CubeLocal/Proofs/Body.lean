-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Geometry
public import Midpoint.Support.CubeLocal.Proofs.BMCompact
public import Midpoint.Support.CubeLocal.Proofs.BodyEq
public import Midpoint.Support.CubeLocal.Proofs.Overlap
public import Midpoint.Support.CubeLocal.Proofs.CubeMoments
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Covariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

open scoped symmDiff
variable {n : ℕ} {K : Set (Space n)}

theorem Body.gap_log (hk : Body K) :
    gap (unif K) = Real.log (vol K ^ 2) - Real.log (12 ^ n * (cov (unif K)).det) := by
  rw [gap, hk.entropy, Real.log_mul (by positivity)
    (RadialGap.cov_posDef hk).det_pos.ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem Body.gap_eq_zero (hk : Body K) :
    gap (unif K) = 0 ↔ vol K ^ 2 = 12 ^ n * (cov (unif K)).det := by
  rw [hk.gap_log, sub_eq_zero]
  constructor
  · exact fun h => Real.log_injOn_pos (pow_pos hk.vol_pos 2)
      (mul_pos (show (0 : ℝ) < 12 ^ n by positivity) (RadialGap.cov_posDef hk).det_pos) h
  · exact congrArg Real.log

theorem Body.det_bound (hk : Body K) (hg : 0 ≤ gap (unif K)) :
    12 ^ n * (cov (unif K)).det ≤ vol K ^ 2 := by
  rw [hk.gap_log, sub_nonneg] at hg
  exact (Real.log_le_log_iff (mul_pos (by positivity) (RadialGap.cov_posDef hk).det_pos)
    (pow_pos hk.vol_pos _)).mp hg

theorem body_to_cube (hn : 2 ≤ n) (hk : Body K) (hb : bm K ≤ 1 + radius n) :
    ∃ B : Frame n, sandwiched (B '' K) (radius n) := by
  obtain ⟨h₁, B, hi, ho⟩ := bm_attained hn hk
  have hpos : 0 < bm K := lt_of_lt_of_le zero_lt_one h₁
  have hr := hpos.trans_le hb
  refine ⟨B, ?_, ho⟩
  rintro _ ⟨x, hx, rfl⟩
  let a := bm K / (1 + radius n)
  have ha : 0 ≤ a := div_nonneg hpos.le hr.le
  have ha' : a ≤ 1 := (div_le_one hr).mpr hb
  have hz : (0 : Space n) ∈ cube n :=
    ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  have hm : a • x ∈ cube n := by
    simpa using (cube_body n).convex hx hz ha (sub_nonneg.mpr ha') (by ring)
  apply hi
  refine ⟨a • x, hm, ?_⟩
  change (bm K)⁻¹ • (a • x) = (1 + radius n)⁻¹ • x
  rw [smul_smul, show (bm K)⁻¹ * a = (1 + radius n)⁻¹ by unfold a; field_simp]

theorem defect_of_frame {C : ℝ} (hfit : Fitted C) (hn : 2 ≤ n) (hk : Body K)
    (hb : bm K ≤ 1 + radius n) :
    ∃ A : Frame n, defect K (A '' cube n) ≤ C * gap (unif K) := by
  obtain ⟨B, hB⟩ := body_to_cube hn hk hb
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨A, _, _, h⟩ := hfit n hn _ (hk.frame B) _ (by unfold radius; positivity) le_rfl hB
  rw [RadialGap.gap_image hk] at h
  refine ⟨A.trans B.symm, ?_⟩
  have he : B '' (A.trans B.symm '' cube n) = A '' cube n := by
    rw [image_image]
    simp
  have hr := RadialGap.symmDiff_ratio_image B K (A.trans B.symm '' cube n)
  rw [he] at hr
  exact le_trans hr.symm.le h

theorem body_of_fit {C : ℝ} (hC : 0 < C) (hfit : Fitted C)
    : BodyBound C⁻¹ := by
  intro n hn K hk hb
  obtain ⟨A, hA⟩ := defect_of_frame hfit hn hk hb
  have htv := (distCube_le (unif K) A).trans (tv_unif_le_symmdiff hk (frame_cube A))
  have hlow : C⁻¹ * distCube (unif K) ≤ gap (unif K) :=
    (inv_mul_le_iff₀ hC).mpr (htv.trans hA)
  have hgap := le_trans (mul_nonneg (inv_pos.mpr hC).le (distCube_nonneg _)) hlow
  refine ⟨hlow, hk.det_bound hgap, hk.gap_eq_zero.symm.trans ⟨?_, ?_⟩⟩
  · intro h
    rw [h, mul_zero] at hA
    have hz := (div_le_iff₀ (frame_cube A).vol_pos).mp hA
    rw [zero_mul] at hz
    exact ⟨A, body_eq_of_null_symmdiff hk (frame_cube A) (le_antisymm hz measureReal_nonneg)⟩
  · rintro ⟨B, rfl⟩
    rw [RadialGap.gap_image (cube_body n), gap_cube]

end CubeLocal
