-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Frame
public import Midpoint.Support.CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open Matrix
variable {n : ℕ} {K : Set (Space n)}

theorem cov_entry (hK : Body K) (i j : Fin n) :
    cov (unif K) i j = (∫ x in K, x i * x j) / vol K := by
  change (∫ x, x i * x j * unif K x) = _
  have he (x : Space n) : x i * x j * unif K x =
      K.indicator (fun y => y i * y j * (vol K)⁻¹) x := by
    by_cases hx : x ∈ K <;> simp [unif, hx]
  simp_rw [he]
  rw [integral_indicator hK.compact.measurableSet, integral_mul_const, div_eq_mul_inv]

theorem cov_bilinear (hK : Body K) (v w : Space n) :
    v ⬝ᵥ ((cov (unif K)) *ᵥ w) = (∫ x in K, (v ⬝ᵥ x) * (x ⬝ᵥ w)) / vol K := by
  simp only [dotProduct, mulVec, cov_entry hK]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hi (i j : Fin n) : IntegrableOn (fun x : Space n => v i * x i * (x j * w j)) K :=
    (by fun_prop : Continuous (fun x : Space n => v i * x i * (x j * w j))).continuousOn.integrableOn_compact hK.compact
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ x : Space n, v i * x i * (x j * w j) = v i * (x i * x j) * w j by
    intro x; ring]
  rw [integral_mul_const, integral_const_mul]
  ring

private theorem linear_sq_pos (hK : Body K) {v : Space n} (hv : v ≠ 0) :
    0 < ∫ x in K, (v ⬝ᵥ x)^2 := by
  have hcont : Continuous (fun x : Space n => (v ⬝ᵥ x)^2) := by unfold dotProduct; fun_prop
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (v ⬝ᵥ x))
    (hcont.continuousOn.integrableOn_compact hK.compact)).2 ?_
  apply lt_of_lt_of_le _ (measure_mono (inter_subset_inter_right _ (interior_subset (s := K))))
  apply (hcont.isOpen_support.inter isOpen_interior).measure_pos volume
  by_contra hempty
  have hz (x : Space n) (hx : x ∈ interior K) : v ⬝ᵥ x = 0 := by
    by_contra hn
    exact hempty ⟨x, pow_ne_zero 2 hn, hx⟩
  obtain ⟨x,hx⟩ := hK.interiorNonempty
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior K := by
    have ht : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    exact (ht.continuousWithinAt) (isOpen_interior.mem_nhds (by simpa using hx))
  obtain ⟨t, ht, ht'⟩ := (hm.and self_mem_nhdsWithin).exists
  have he := hz _ ht
  rw [dotProduct_add, hz x hx, zero_add, dotProduct_smul, smul_eq_mul] at he
  exact hv (dotProduct_self_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (show 0 < t from ht').ne'))

/-- Full dimensionality makes the covariance strictly positive definite. -/
theorem cov_posDef (hK : Body K) : (cov (unif K)).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply, star_trivial, cov_entry hK]
    simp_rw [mul_comm]
  · intro v hv
    rw [star_trivial, cov_bilinear hK]
    simp_rw [dotProduct_comm (w := v), ← sq]
    exact div_pos (linear_sq_pos hK hv) hK.vol_pos

theorem cov_trace (hK : Body K) :
    (cov (unif K)).trace = (∫ x in K, sqNorm x) / vol K := by
  unfold sqNorm
  rw [integral_finsetSum _ (fun i _ =>
    (by fun_prop : Continuous (fun x : Space n => x i ^ 2)).continuousOn.integrableOn_compact hK.compact),
    Finset.sum_div]
  simp [trace, cov_entry hK, sq]

/-- The logarithmic determinant bound, by summing the tangent inequality
at the arithmetic mean of the eigenvalues. -/
theorem logdet_le_trace {M : Mat n} (hM : M.PosDef) (hn : 0 < n) :
    Real.log M.det ≤ (n:ℝ) * Real.log (M.trace / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ht := hM.trace_pos
  have hp : 0 < M.trace / n := by positivity
  let e := hM.1.eigenvalues
  have he (i : Fin n) : 0 < e i := hM.eigenvalues_pos i
  have hd : M.det = ∏ i, e i := by simpa [e] using hM.1.det_eq_prod_eigenvalues
  have hs : M.trace = ∑ i, e i := by simpa [e] using hM.1.trace_eq_sum_eigenvalues
  have hlog (i : Fin n) : Real.log (e i) - Real.log (M.trace / n) ≤
      e i / (M.trace / n) - 1 := by
    rw [← Real.log_div (he i).ne' hp.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (he i) hp)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← hs,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul, mul_one,
    show M.trace / (M.trace / n) = n by field_simp] at hsum
  rw [hd, Real.log_prod (fun i _ => (he i).ne')]
  linarith

theorem vol_image (A : Frame n) (S : Set (Space n)) :
    vol (A '' S) = |LinearMap.det A.toLinearMap| * vol S := by
  unfold vol Measure.real
  rw [show A '' S = A.toLinearMap '' S from rfl,
    Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem symmDiff_ratio_image (A : Frame n) (S T : Set (Space n)) :
    vol ((A '' S) ∆ (A '' T)) / vol (A '' T) = vol (S ∆ T) / vol T := by
  rw [← Set.image_symmDiff A.injective, vol_image, vol_image,
    mul_div_mul_left _ _ (abs_ne_zero.mpr (show LinearMap.det A.toLinearMap ≠ 0 from
      (by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det A).ne_zero)))]

theorem cov_image (hK : Body K) (A : Frame n) :
    cov (unif (A '' K)) =
      A.toLinearMap.toMatrix' * cov (unif K) * A.toLinearMap.toMatrix'ᵀ := by
  let M := A.toLinearMap.toMatrix'
  have hc (x : Space n) (i : Fin n) : A x i = (M i) ⬝ᵥ x :=
    congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap x).symm i
  have hd : |LinearMap.det A.toLinearMap| ≠ 0 := abs_ne_zero.mpr (by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det A).ne_zero)
  ext i j
  rw [cov_entry (hK.frame A), vol_image]
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hK.compact.measurableSet
    (f := A) (f' := fun _ => A.toContinuousLinearEquiv.toContinuousLinearMap)
    (fun x _ => A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    A.injective.injOn (fun x => x i * x j)
  change (∫ x in A '' K, x i * x j) =
    ∫ x in K, |LinearMap.det A.toLinearMap| * (A x i * A x j) at he
  rw [he, integral_const_mul, mul_div_mul_left _ _ hd]
  change _ = (M * cov (unif K) * Mᵀ) i j
  rw [Matrix.mul_assoc]
  change _ = (M i) ⬝ᵥ ((cov (unif K)) *ᵥ M j)
  rw [cov_bilinear hK]
  simp_rw [hc, dotProduct_comm (v := M j)]

theorem gap_image (hK : Body K) (A : Frame n) :
    gap (unif (A '' K)) = gap (unif K) := by
  have hd : LinearMap.det A.toLinearMap ≠ 0 := (by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det A).ne_zero)
  have hc := (cov_posDef hK).det_pos.ne'
  rw [gap, gap, (hK.frame A).entropy, hK.entropy, vol_image, cov_image hK, det_mul, det_mul,
    det_transpose, LinearMap.det_toMatrix', Real.log_mul (mul_ne_zero hd hc) hd,
    Real.log_mul hd hc, Real.log_mul (abs_ne_zero.mpr hd) hK.vol_pos.ne', Real.log_abs]
  ring

end RadialGap
end CubeLocal
