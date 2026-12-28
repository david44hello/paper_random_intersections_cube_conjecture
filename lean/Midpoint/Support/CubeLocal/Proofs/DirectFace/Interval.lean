-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Average
public import Midpoint.Support.CubeLocal.Proofs.DirectScalar

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

def profile (x : ℝ) := x * (1-x)
def c : ℝ := 23/10
def combine (a b : ℝ) := Real.sqrt (a^2 + c^2*b^2)

theorem profile_nn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ profile x :=
  mul_nonneg hx.1 (sub_nonneg.mpr hx.2)

theorem combine_nn (a b : ℝ) : 0 ≤ combine a b := Real.sqrt_nonneg _
theorem combine_sq (a b : ℝ) : combine a b ^ 2 = a^2 + c^2*b^2 := Real.sq_sqrt (by positivity)

theorem combine_le {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : combine a b ≤ a + c * |b| := by
  have hc : 0 < c := by norm_num [c]
  rw [← sq_le_sq₀ (combine_nn _ _) (by positivity), combine_sq]
  nlinarith [sq_abs b,mul_nonneg (mul_nonneg ha hc.le) (abs_nonneg b),
    congrArg (fun x => c^2*x) (sq_abs b)]

theorem profile_mean {u : ℝ → ℝ} (hu : Continuous u) (b : ℝ) :
    profile (∫ t, u t ∂marginal) ≤
      (∫ t, profile (u t) ∂marginal) + ∫ t, (u t - b)^2 ∂marginal := by
  simp only [profile,mul_sub,mul_one,← sq, sub_sq]
  rw [integral_sub (intM hu) (intM (by fun_prop)),
    integral_add (intM (by fun_prop)) (integrable_const _),
    integral_sub (intM (by fun_prop)) (intM (by fun_prop)), integral_mul_const, integral_const_mul,
    integral_const, probReal_univ,one_smul]
  nlinarith [sq_nonneg ((∫ t, u t ∂marginal) - b)]

/-- One-dimensional Bobkov calculation for a barycenter of fibers.
The linear identity is all that is needed of the averaged derivative v. -/
theorem interval {u v R : ℝ → ℝ} (hu : Continuous u) (hv : Integrable v marginal)
    (hr : Integrable R marginal) (hb : ∀ t ∈ Icc (-1:ℝ) 1, u t ∈ Icc (0:ℝ) 1)
    (hp : Polar (fun t => u t - u 0) v (fun t => u t - u 0) v)
    (hR : ∀ᵐ t ∂marginal, combine (profile (u t)) (v t) ≤ R t) :
    profile (∫ t, u t ∂marginal) ≤ ∫ t, R t ∂marginal := by
  have hc : Continuous (fun t => u t - u 0) := by fun_prop
  have hh := mean_sq_bound hc hv hp
  have hI : Integrable (fun t => 2 * |u t - u 0| * |v t|) marginal := by
    convert! int_mul (f := fun t => 2 * |u t - u 0|) (by fun_prop) hv.abs using 1
    ext t; ring
  have hi := integral_mono_ae (μ := marginal)
    (f := fun t => 23/10 * (2 * |u t-u 0| * |v t|))
    (g := fun t => 2 * (R t - profile (u t)) + 3/10 * (u t-u 0)^2)
    (hI.const_mul _) (((hr.sub (intM (by unfold profile; fun_prop))).const_mul _).add
      ((intM (by fun_prop)).const_mul _)) (by
        filter_upwards [aeI,hR] with t ht he
        have hs := direct_face_scalar (hb t ht) (hb 0 (by norm_num)) (abs_nonneg (v t))
        rw [sq_abs] at hs
        unfold combine profile c at he
        unfold profile
        linarith)
  rw [integral_const_mul,integral_add
    (f := fun t => 2 * (R t - profile (u t))) (g := fun t => 3/10 * (u t-u 0)^2)
    ((hr.sub (intM (by unfold profile; fun_prop))).const_mul _)
    ((intM (by fun_prop)).const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hr (intM (by unfold profile; fun_prop))] at hi
  linarith [profile_mean hu (u 0)]

end Direct
end Face
end CubeLocal
