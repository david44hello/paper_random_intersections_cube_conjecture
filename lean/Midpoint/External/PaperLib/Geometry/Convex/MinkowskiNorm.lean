-- Adapted from https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Geometry/Convex/MinkowskiNorm.lean
-- Apache-2.0, see licenses/FormalPapers-Apache-2.0.txt. Selected declarations and revised imports.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Slope

/-! The gauge norm of a centered symmetric convex body, with closed unit ball
equal to the original body. This extract omits the planar examples. -/

@[expose] public section

open Metric Set Filter
open scoped Topology Pointwise

namespace Convex

/-! ### Centered symmetric convex bodies -/

section CenteredSymmetricConvexBody

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset $K \subseteq E$ of a real normed space is a centered symmetric convex body if it is
convex, closed, bounded, contains $0$ in its interior, and is centrally symmetric
($-K \subseteq K$). -/
def IsCenteredSymmetricConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsClosed K ∧ Bornology.IsBounded K ∧ (0 : E) ∈ interior K ∧ ∀ x ∈ K, -x ∈ K

namespace IsCenteredSymmetricConvexBody

variable {K : Set E}

/-- A centered symmetric convex body is convex. -/
theorem convex (hK : IsCenteredSymmetricConvexBody K) : Convex ℝ K := hK.1

/-- A centered symmetric convex body is closed. -/
theorem isClosed (hK : IsCenteredSymmetricConvexBody K) : IsClosed K := hK.2.1

/-- A centered symmetric convex body is bounded. -/
theorem isBounded (hK : IsCenteredSymmetricConvexBody K) : Bornology.IsBounded K := hK.2.2.1

/-- The origin lies in the interior of a centered symmetric convex body. -/
theorem zero_mem_interior (hK : IsCenteredSymmetricConvexBody K) : (0 : E) ∈ interior K :=
  hK.2.2.2.1

/-- A centered symmetric convex body is centrally symmetric. -/
theorem neg_mem (hK : IsCenteredSymmetricConvexBody K) {x : E} (hx : x ∈ K) : -x ∈ K :=
  hK.2.2.2.2 x hx

/-- A centered symmetric convex body is a neighborhood of the origin. -/
theorem mem_nhds_zero (hK : IsCenteredSymmetricConvexBody K) : K ∈ 𝓝 (0 : E) :=
  mem_interior_iff_mem_nhds.mp hK.zero_mem_interior

/-- A centered symmetric convex body is absorbent over `ℝ`. -/
theorem absorbent (hK : IsCenteredSymmetricConvexBody K) : Absorbent ℝ K :=
  absorbent_nhds_zero hK.mem_nhds_zero

/-- A centered symmetric convex body is balanced over `ℝ`. -/
theorem balanced (hK : IsCenteredSymmetricConvexBody K) : Balanced ℝ K := by
  intro a ha; rw [Real.norm_eq_abs, abs_le] at ha
  rintro _ ⟨x, hx, rfl⟩
  have hmem := hK.convex hx (hK.neg_mem hx) (by linarith : 0 ≤ (1 + a) / 2)
    (by linarith : 0 ≤ (1 - a) / 2) (by ring)
  have hcomb : ((1 + a) / 2) • x + ((1 - a) / 2) • (-x) = a • x := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  rwa [hcomb] at hmem

/-- A centered symmetric convex body is von Neumann bounded over `ℝ`. -/
theorem isVonNBounded (hK : IsCenteredSymmetricConvexBody K) : Bornology.IsVonNBounded ℝ K :=
  (NormedSpace.isVonNBounded_iff ℝ).mpr hK.isBounded

/-- The Minkowski gauge of a centered symmetric convex body vanishes iff `x = 0`. -/
theorem gauge_eq_zero_iff (hK : IsCenteredSymmetricConvexBody K) {x : E} : gauge K x = 0 ↔ x = 0 :=
  gauge_eq_zero hK.absorbent hK.isVonNBounded

/-- A point lies in a centered symmetric convex body iff its Minkowski gauge is at most `1`. -/
theorem mem_iff_gauge_le_one (hK : IsCenteredSymmetricConvexBody K) {x : E} :
    x ∈ K ↔ gauge K x ≤ 1 := by
  simpa [hK.isClosed.closure_eq] using
    (gauge_le_one_iff_mem_closure hK.convex hK.mem_nhds_zero).symm

/-- Subadditivity of the Minkowski gauge of a centered symmetric convex body. -/
theorem gauge_add_le (hK : IsCenteredSymmetricConvexBody K) (x y : E) :
    gauge K (x + y) ≤ gauge K x + gauge K y := _root_.gauge_add_le hK.convex hK.absorbent x y

/-- Absolute homogeneity of the Minkowski gauge of a centered symmetric convex body. -/
theorem gauge_smul (hK : IsCenteredSymmetricConvexBody K) (r : ℝ) (x : E) :
    gauge K (r • x) = |r| * gauge K x := by
  simpa [Real.norm_eq_abs] using _root_.gauge_smul hK.balanced r x

/-- The Minkowski gauge of a centered symmetric convex body is equivalent to the ambient norm. -/
theorem exists_gauge_equiv_norm (hK : IsCenteredSymmetricConvexBody K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : E, c * ‖x‖ ≤ gauge K x ∧ gauge K x ≤ C * ‖x‖ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hK.mem_nhds_zero
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR'_sub : K ⊆ closedBall (0 : E) R' :=
    hR_sub.trans (closedBall_subset_closedBall (le_max_left R 1))
  refine ⟨R'⁻¹, r⁻¹, inv_pos.mpr hR'_pos, inv_pos.mpr hr_pos, fun x ↦ ⟨?_, ?_⟩⟩
  · have hlow : ‖x‖ / R' ≤ gauge K x :=
      le_gauge_of_subset_closedBall hK.absorbent hR'_pos.le hR'_sub
    simpa [div_eq_inv_mul] using hlow
  · have hhi : r * gauge K x ≤ ‖x‖ := mul_gauge_le_norm hr_sub
    calc gauge K x = r⁻¹ * (r * gauge K x) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
      _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hr_pos.le)

end IsCenteredSymmetricConvexBody

end CenteredSymmetricConvexBody

/-! ### Minkowski normed spaces -/

section MinkowskiNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Type wrapper equipping a real normed space `E` with the Minkowski gauge norm of a centered
symmetric convex body `K ⊆ E`. -/
@[ext]
structure MinkowskiNormedSpace (K : Set E) (hK : IsCenteredSymmetricConvexBody K) where
  /-- Unwrap an element of `MinkowskiNormedSpace K hK` back to the ambient normed space `E`. -/
  ofMinkowski : E

namespace MinkowskiNormedSpace

variable {K : Set E} {hK : IsCenteredSymmetricConvexBody K}

/-- Wrap an element of `E` into `MinkowskiNormedSpace K hK`. -/
def toMinkowski (K : Set E) (hK : IsCenteredSymmetricConvexBody K) (x : E) :
    MinkowskiNormedSpace K hK := ⟨x⟩

/-- Additive commutative group structure on `MinkowskiNormedSpace K hK`. -/
instance instAddCommGroup : AddCommGroup (MinkowskiNormedSpace K hK) where
  zero := ⟨0⟩; add x y := ⟨x.ofMinkowski + y.ofMinkowski⟩; neg x := ⟨-x.ofMinkowski⟩
  sub x y := ⟨x.ofMinkowski - y.ofMinkowski⟩
  nsmul n x := ⟨n • x.ofMinkowski⟩; zsmul n x := ⟨n • x.ofMinkowski⟩
  add_assoc x y z := MinkowskiNormedSpace.ext (add_assoc x.ofMinkowski y.ofMinkowski z.ofMinkowski)
  zero_add x := MinkowskiNormedSpace.ext (zero_add x.ofMinkowski)
  add_zero x := MinkowskiNormedSpace.ext (add_zero x.ofMinkowski)
  nsmul_zero x := MinkowskiNormedSpace.ext (zero_nsmul x.ofMinkowski)
  nsmul_succ n x := MinkowskiNormedSpace.ext (succ_nsmul x.ofMinkowski n)
  zsmul_zero' x := MinkowskiNormedSpace.ext (zero_zsmul x.ofMinkowski)
  zsmul_succ' n x := MinkowskiNormedSpace.ext (SubNegMonoid.zsmul_succ' n x.ofMinkowski)
  zsmul_neg' n x := MinkowskiNormedSpace.ext (SubNegMonoid.zsmul_neg' n x.ofMinkowski)
  sub_eq_add_neg x y := MinkowskiNormedSpace.ext (sub_eq_add_neg x.ofMinkowski y.ofMinkowski)
  neg_add_cancel x := MinkowskiNormedSpace.ext (neg_add_cancel x.ofMinkowski)
  add_comm x y := MinkowskiNormedSpace.ext (add_comm x.ofMinkowski y.ofMinkowski)

/-- Real vector space structure on `MinkowskiNormedSpace K hK`. -/
instance instModule : Module ℝ (MinkowskiNormedSpace K hK) where
  smul r x := ⟨r • x.ofMinkowski⟩
  one_smul x := MinkowskiNormedSpace.ext (one_smul ℝ x.ofMinkowski)
  mul_smul a b x := MinkowskiNormedSpace.ext (mul_smul a b x.ofMinkowski)
  smul_zero a := MinkowskiNormedSpace.ext (smul_zero a)
  smul_add a x y := MinkowskiNormedSpace.ext (smul_add a x.ofMinkowski y.ofMinkowski)
  add_smul a b x := MinkowskiNormedSpace.ext (add_smul a b x.ofMinkowski)
  zero_smul x := MinkowskiNormedSpace.ext (zero_smul ℝ x.ofMinkowski)

@[simp, grind =] lemma ofMinkowski_smul (r : ℝ) (x : MinkowskiNormedSpace K hK) :
    (r • x).ofMinkowski = r • x.ofMinkowski := rfl

/-- Canonical `ℝ`-linear equivalence `MinkowskiNormedSpace K hK ≃ₗ[ℝ] E`. -/
def linearEquiv (K : Set E) (hK : IsCenteredSymmetricConvexBody K) :
    MinkowskiNormedSpace K hK ≃ₗ[ℝ] E where
  toFun := ofMinkowski; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun := toMinkowski K hK; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] lemma linearEquiv_apply (x : MinkowskiNormedSpace K hK) :
    linearEquiv K hK x = x.ofMinkowski := rfl

/-- Minkowski gauge norm on `MinkowskiNormedSpace K hK`. -/
noncomputable instance instNorm : Norm (MinkowskiNormedSpace K hK) :=
  ⟨fun x ↦ gauge K x.ofMinkowski⟩

/-- The norm on `MinkowskiNormedSpace K hK` is the Minkowski gauge `gauge K`. -/
@[simp, grind =] theorem norm_eq_gauge (x : MinkowskiNormedSpace K hK) :
    ‖x‖ = gauge K x.ofMinkowski := rfl

/-- `NormedAddCommGroup` structure on `MinkowskiNormedSpace K hK` induced by `gauge K`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (MinkowskiNormedSpace K hK) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg := fun x ↦ gauge_nonneg x.ofMinkowski
      norm_eq_zero_iff := fun x ↦ by
        rw [norm_eq_gauge, hK.gauge_eq_zero_iff]
        exact ⟨fun h ↦ MinkowskiNormedSpace.ext h, fun h ↦ congrArg ofMinkowski h⟩
      norm_smul := fun r x ↦ by
        rw [norm_eq_gauge, norm_eq_gauge, ofMinkowski_smul, Real.norm_eq_abs]
        exact hK.gauge_smul r x.ofMinkowski
      norm_triangle := fun x y ↦ hK.gauge_add_le x.ofMinkowski y.ofMinkowski }

/-- `NormedSpace ℝ` structure on `MinkowskiNormedSpace K hK` induced by `gauge K`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (MinkowskiNormedSpace K hK) where
  norm_smul_le r x := by
    rw [norm_eq_gauge, norm_eq_gauge, ofMinkowski_smul, Real.norm_eq_abs]
    exact (hK.gauge_smul r x.ofMinkowski).le

/-- Membership in the closed unit ball of `MinkowskiNormedSpace K hK` is membership in `K`. -/
theorem mem_closedBall_zero_one_iff {x : MinkowskiNormedSpace K hK} :
    x ∈ closedBall (0 : MinkowskiNormedSpace K hK) 1 ↔ x.ofMinkowski ∈ K := by
  rw [mem_closedBall_zero_iff, norm_eq_gauge, hK.mem_iff_gauge_le_one]

/-- Canonical continuous linear equivalence `MinkowskiNormedSpace K hK ≃L[ℝ] E`. -/
noncomputable def continuousLinearEquiv (K : Set E) (hK : IsCenteredSymmetricConvexBody K) :
    MinkowskiNormedSpace K hK ≃L[ℝ] E where
  toLinearEquiv := linearEquiv K hK
  continuous_toFun := by
    obtain ⟨c, _, hc_pos, _, hle⟩ := hK.exists_gauge_equiv_norm
    exact ((linearEquiv K hK).toLinearMap.mkContinuous c⁻¹ fun x ↦ by
      have h1 : c * ‖x.ofMinkowski‖ ≤ ‖x‖ := (hle x.ofMinkowski).1
      calc ‖(linearEquiv K hK) x‖ = c⁻¹ * (c * ‖x.ofMinkowski‖) := by
            rw [linearEquiv_apply, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)).continuous
  continuous_invFun := by
    obtain ⟨_, C, _, _, hle⟩ := hK.exists_gauge_equiv_norm
    exact ((linearEquiv K hK).symm.toLinearMap.mkContinuous C fun x ↦ (hle x).2).continuous

/-- Finite-dimensionality transfers from `E` to `MinkowskiNormedSpace K hK`. -/
instance instModuleFinite [Module.Finite ℝ E] : Module.Finite ℝ (MinkowskiNormedSpace K hK) :=
  Module.Finite.equiv (linearEquiv K hK).symm

/-- The Minkowski normed space has the same `ℝ`-dimension as the ambient space `E`. -/
@[simp] theorem finrank_eq : Module.finrank ℝ (MinkowskiNormedSpace K hK) = Module.finrank ℝ E :=
  (linearEquiv K hK).finrank_eq

end MinkowskiNormedSpace

end MinkowskiNormedSpace

end Convex
