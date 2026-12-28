-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Compactness
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

theorem zero_interior (hK : Body K) : (0 : Space n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.interiorNonempty
  have hn : -x ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    have ht : Tendsto (fun y : Space n => -y) (𝓝 (-x)) (𝓝 x) := by
      simpa using continuous_neg.tendsto (-x)
    filter_upwards [ht (mem_interior_iff_mem_nhds.mp hx)] with y hy
    simpa using hK.symm _ hy
  simpa [mid] using mid_mem hK.convex.interior hx hn

def colSet (K : Set (Space n)) : Set (Mat n) := {A | ∀ i, A.col i ∈ K}

theorem colSet_compact (hK : IsCompact K) : IsCompact (colSet K) := by
  let f : (Fin n → Space n) → Mat n := fun v => Matrix.of (fun i j => v j i)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).comp (continuous_apply j)
  have he : colSet K = f '' (univ.pi fun _ : Fin n => K) := by
    ext A
    constructor
    · intro h
      exact ⟨A.col, fun i _ => h i, rfl⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi (fun _ => hK)).image hf

theorem max_columns (hK : Body K) :
    ∃ A : Mat n, A ∈ colSet K ∧ IsUnit A.det ∧ ∀ B ∈ colSet K, |B.det| ≤ |A.det| := by
  obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (zero_interior hK))
  let B := (r/2) • (1 : Mat n)
  have hb : B ∈ colSet K := by
    intro i
    apply hrK
    have he : B.col i = Pi.single i (r/2) := by
      ext j
      by_cases hij : j = i <;> simp [B, hij]
    rw [he, Metric.mem_ball, dist_zero_right, Pi.norm_single, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hn : B.det ≠ 0 := by
    unfold B
    rw [Matrix.det_smul, Matrix.det_one]
    positivity
  obtain ⟨A, ha, hm⟩ := (colSet_compact hK.compact).exists_isMaxOn ⟨B,hb⟩
    (continuous_id.matrix_det.abs.continuousOn)
  exact ⟨A, ha, isUnit_iff_ne_zero.mpr (abs_pos.mp ((abs_pos.mpr hn).trans_le (hm hb))),
    fun _ h => hm h⟩

def matrixFrame (A : Mat n) (ha : IsUnit A.det) : Frame n where
  toFun := A.mulVecLin
  invFun := (A⁻¹).mulVecLin
  left_inv x := by
    change A⁻¹ *ᵥ (A *ᵥ x) = x
    rw [mulVec_mulVec, nonsing_inv_mul _ ha, one_mulVec]
  right_inv x := by
    change A *ᵥ (A⁻¹ *ᵥ x) = x
    rw [mulVec_mulVec, mul_nonsing_inv _ ha, one_mulVec]
  map_add' := A.mulVecLin.map_add
  map_smul' := A.mulVecLin.map_smul

theorem update_col_mem {A : Mat n} (ha : A ∈ colSet K)
    {x : Space n} (hx : x ∈ K) (i : Fin n) : A.updateCol i x ∈ colSet K := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [show (A.updateCol i x).col i = x by ext; simp] using hx
  · rw [show (A.updateCol i x).col j = A.col j by ext; simp [Matrix.updateCol_ne h]]
    exact ha j

/-- Maximizing the determinant on K itself gives the normalization needed
for compactness, without minimizing the outer volume. -/
theorem normalization (n : ℕ) : Normalization n := by
  intro K hK
  obtain ⟨A, ha, hd, hm⟩ := max_columns hK
  let T := matrixFrame A hd
  refine ⟨T.symm, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply cube_mem.mpr
    intro i
    have h := hm _ (update_col_mem ha hx i)
    rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer A x hd,
      Pi.smul_apply, smul_eq_mul, abs_mul] at h
    change |(A⁻¹ *ᵥ x) i| ≤ 1
    exact (mul_le_mul_iff_right₀ (abs_pos.mpr hd.ne_zero)).mp (by simpa using h)
  · intro i
    refine ⟨T (Pi.single i 1), ?_, T.symm_apply_apply _⟩
    change A *ᵥ Pi.single i 1 ∈ K
    rw [Matrix.mulVec_single_one]
    exact ha i

end Midpoint
