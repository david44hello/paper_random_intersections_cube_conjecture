-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.WeightBound
public import Midpoint.Support.CubeLocal.Proofs.Face.Approx
public import Midpoint.Uniform
public import Midpoint.Examples

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint

def D (t : ℝ) := t - t * Real.log t
def Q (t : ℝ) := t * D t

theorem D_eq (t : ℝ) : D t = t * L t := by
  by_cases ht : t = 0
  · simp [D,ht]
  rw [L,ite_eq_right ht,Real.log_div (Real.exp_pos _).ne' ht,Real.log_exp,D]
  ring

theorem Q_eq (t : ℝ) : Q t = t^2 * L t := by rw [Q,D_eq]; ring

@[fun_prop] theorem D_cont : Continuous D := continuous_id.sub Real.continuous_mul_log
@[fun_prop] theorem Q_cont : Continuous Q := continuous_id.mul D_cont
@[simp] theorem D_zero : D 0 = 0 := by simp [D]
@[simp] theorem Q_zero : Q 0 = 0 := by simp [Q]

theorem D_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ D x :=
  sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hx (Real.log_nonpos hx hx')).trans hx)

theorem Q_nonneg {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ Q x :=
  mul_nonneg hx (D_nonneg hx hx')

theorem D_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt D (-Real.log x) x := by
  have h := (hasDerivAt_id' x).sub ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne'))
  exact h.congr_deriv (by field_simp; ring)

theorem Q_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt Q (D x - x*Real.log x) x := by
  exact ((hasDerivAt_id' x).mul (D_deriv hx)).congr_deriv (by ring)

theorem D_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : D x ≤ D y := by
  apply compare_ends h D_cont.continuousOn
  intro t ht
  have ht' := hx.trans_lt ht.1
  exact ⟨_,D_deriv ht',neg_nonneg.mpr (Real.log_nonpos ht'.le (ht.2.le.trans hy))⟩

theorem Q_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : Q x ≤ Q y :=
  mul_le_mul h (D_mono hx h hy) (D_nonneg hx (h.trans hy)) (hx.trans h)

theorem Q_compare {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
    (hd : y ≤ 2*x) : Q y ≤ 4 * Q x := by
  rcases hx.eq_or_lt with hx | hx
  · have hy' : y = 0 := by linarith
    simp [hy',← hx]
  have hy' := hx.trans_le h
  have hl : L y ≤ L x := by
    rw [L,L,ite_eq_right hy'.ne',ite_eq_right hx.ne',
      Real.log_div (Real.exp_pos _).ne' hy'.ne', Real.log_div (Real.exp_pos _).ne' hx.ne']
    exact sub_le_sub_left (Real.log_le_log hx h) _
  rw [Q_eq,Q_eq,← mul_assoc]
  exact mul_le_mul (by nlinarith [pow_le_pow_left₀ hy'.le hd 2]) hl
    (zero_le_one.trans (L_pos hy' hy)) (by positivity)

variable {n : ℕ}

def distCoord (x : Space n) (i : Fin n) := 1 - |x i|

/-- A common radial weight and a second weight capped one layer farther in. -/
def common (x : Space n) := Q (faceDistance x)
def capped (i : Fin n) (x : Space n) := Q (min (2*faceDistance x) (distCoord x i))
def reward (i : Fin n) (x : Space n) :=
  |x i| * D (max 0 (2*faceDistance x - distCoord x i))

@[fun_prop] theorem faceDistance_cont : Continuous (faceDistance (n := n)) := by
  unfold faceDistance; fun_prop

@[fun_prop] theorem common_cont : Continuous (common (n := n)) := Q_cont.comp faceDistance_cont
@[fun_prop] theorem capped_cont (i : Fin n) : Continuous (capped i) := by
  unfold capped distCoord; fun_prop
@[fun_prop] theorem reward_cont (i : Fin n) : Continuous (reward i) := by
  unfold reward distCoord; fun_prop

theorem face_le (x : Space n) (i : Fin n) : faceDistance x ≤ distCoord x i :=
  sub_le_sub_left (norm_le_pi_norm x i) _

theorem face_nn {x : Space n} (hx : x ∈ cube n) : 0 ≤ faceDistance x := by
  apply sub_nonneg.mpr
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact cube_mem.mp hx

theorem distCoord_le (x : Space n) (i : Fin n) : distCoord x i ≤ 1 :=
  sub_le_self _ (abs_nonneg _)

theorem face_one (x : Space n) : faceDistance x ≤ 1 :=
  sub_le_self _ (norm_nonneg _)

theorem common_le {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    common x ≤ Q (distCoord x i) := Q_mono (face_nn hx) (face_le x i) (distCoord_le x i)

theorem capped_le {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    capped i x ≤ Q (distCoord x i) := by
  have h := face_nn hx
  exact Q_mono (le_min (by positivity) (h.trans (face_le _ _))) (min_le_right _ _)
    (distCoord_le x i)

theorem capped_common {x : Space n} (hx : x ∈ cube n) (i : Fin n) :
    capped i x ≤ 4 * common x := by
  have h := face_nn hx
  exact Q_compare h (le_min (by linarith) (face_le x i))
    ((min_le_right _ _).trans (distCoord_le _ _)) (min_le_left _ _)

theorem norm_attained (hn : 0 < n) (x : Space n) : ∃ i, |x i| = ‖x‖ := by
  let := (show Nonempty (Fin n) from ⟨⟨0,hn⟩⟩)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  refine ⟨i,le_antisymm (norm_le_pi_norm x i) ?_⟩
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  exact fun j => hi j (Finset.mem_univ j)

theorem reward_nn {x : Space n} (i : Fin n) : 0 ≤ reward i x := by
  apply mul_nonneg (abs_nonneg _)
  exact D_nonneg (le_max_left _ _) (max_le zero_le_one (by linarith [face_le x i,face_one x]))

theorem reward_sum (hn : 0 < n) {x : Space n} (hx : x ∈ cube n) :
    D (faceDistance x) ≤ common x + ∑ i, reward i x := by
  obtain ⟨i,hi⟩ := norm_attained hn x
  have he : reward i x = ‖x‖ * D (faceDistance x) := by
    have h : distCoord x i = faceDistance x := by rw [distCoord,hi,faceDistance]
    rw [reward,hi,h,show 2 * faceDistance x - faceDistance x = faceDistance x by ring,
      max_eq_right (face_nn hx)]
  have h := Finset.single_le_sum (f := fun j => reward j x)
    (fun j _ => reward_nn j) (Finset.mem_univ i)
  rw [he] at h
  unfold common Q faceDistance at *
  linarith

theorem uniform_cube_eq (n : ℕ) : uniform (cube n) = Face.μ n := by
  rw [uniform_restrict (cube_body n), Face.μ_eq]
  have he : volume (cube n) = (2:ℝ≥0∞)^n := by
    rw [← ENNReal.ofReal_toReal (cube_body n).compact.measure_lt_top.ne]
    change ENNReal.ofReal (vol (cube n)) = _
    rw [cube_vol, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have he' : ((2:ℝ≥0∞)^n)⁻¹ = ((2:ℝ≥0∞)⁻¹)^n := by
    have h := congrArg ENNReal.ofReal (inv_pow (2:ℝ) n)
    simpa only [ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),
      ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2:ℝ)^n),
      ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)⁻¹),
      ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h.symm
  rw [he,he']

end Midpoint
