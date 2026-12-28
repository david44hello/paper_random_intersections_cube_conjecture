-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.EventMatrix
public import Mathlib.Analysis.Matrix.LDL

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

private lemma det_eq_prod_of_lower {n : ℕ} (B : Mat n)
    (hB : B.IsLowerTriangular) :
    B.det = ∏ i, B i i := by
  exact Matrix.det_of_isLowerTriangular B hB

private lemma lower_diagonal_entries_ne_zero {n : ℕ} (B : Mat n)
    (hB : B.IsLowerTriangular) (hdet : B.det ≠ 0) :
    ∀ i, B i i ≠ 0 := by
  have hprod : (∏ i, B i i) ≠ 0 := by
    rw [← det_eq_prod_of_lower B hB]
    exact hdet
  intro i
  exact (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)

private lemma det_ne_zero_of_invertible_mat {n : ℕ}
    (B : Mat n) [Invertible B] : B.det ≠ 0 := by
  intro hzero
  have hinv := congrArg Matrix.det (invOf_mul_self B)
  have hbad : (0 : ℝ) = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one, hzero, mul_zero] using hinv
  exact zero_ne_one hbad

private lemma ldl_diagEntries_pos {n : ℕ} (M : Mat n)
    (hM : M.PosDef) :
    ∀ i, 0 < LDL.diagEntries hM i := by
  have hpos : (LDL.diag hM).PosDef := by
    rw [LDL.diag_eq_lowerInv_conj hM]
    exact hM.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_invertible _)
  intro i
  simpa [LDL.diag] using (hpos.diag_pos (i := i))

private lemma ldl_diagonalization_data {n : ℕ} (M : Mat n)
    (hM : M.PosDef) :
    ∃ (B : Mat n) (w : Fin n → ℝ),
      B.IsLowerTriangular ∧ B.det ≠ 0 ∧
      (∀ i, 0 < w i) ∧
      B * M * B.transpose = Matrix.diagonal w := by
  refine ⟨LDL.lowerInv hM, LDL.diagEntries hM,
    LDL.isLowerTriangular_lowerInv hM,
    det_ne_zero_of_invertible_mat _, ldl_diagEntries_pos M hM, ?_⟩
  have htranspose :
      (LDL.lowerInv hM).conjTranspose = (LDL.lowerInv hM).transpose := by
    ext i j
    simp
  simpa only [LDL.diag, htranspose] using
    (LDL.diag_eq_lowerInv_conj hM).symm

private lemma normalize_lower_diagonalization {n : ℕ}
    (M B : Mat n) (w : Fin n → ℝ)
    (hB : B.IsLowerTriangular)
    (hBn : ∀ i, B i i ≠ 0)
    (hw : ∀ i, 0 < w i)
    (hconj : B * M * B.transpose = Matrix.diagonal w) :
    ∃ A : Mat n, A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧
        A * M * A.transpose = Matrix.diagonal v := by
  let d : Fin n → ℝ := fun i => (B i i)⁻¹
  let A : Mat n := Matrix.diagonal d * B
  let v : Fin n → ℝ := fun i => d i * w i * d i
  refine ⟨A, ?_, ?_, v, ?_, ?_⟩
  · intro i j hij
    have hz : B i j = 0 := hB hij
    change (Matrix.diagonal d * B) i j = 0
    simp [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, hz]
  · intro i
    change (Matrix.diagonal d * B) i i = 1
    simp [d, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, hBn i]
  · intro i
    have hd : d i ≠ 0 := inv_ne_zero (hBn i)
    calc
      0 < (d i) ^ 2 * w i := mul_pos (sq_pos_of_ne_zero hd) (hw i)
      _ = v i := by
        dsimp [v]
        ring
  · calc
      A * M * A.transpose =
          Matrix.diagonal d * (B * M * B.transpose) *
            Matrix.diagonal d := by
        simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal d * Matrix.diagonal w *
            Matrix.diagonal d := by
        rw [hconj]
      _ = Matrix.diagonal v := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [v, Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, mul_ite, mul_assoc]
        · simp [Matrix.mul_apply, Matrix.diagonal_apply,
            ite_mul, mul_ite, hij]

theorem unit_ldl {n : ℕ} (M : Mat n) (hM : M.PosDef) :
    ∃ A : Mat n, A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧
      ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A * M * A.transpose = Matrix.diagonal v ∧ M.det = ∏ i, v i := by
  obtain ⟨B, w, hB, hdetB, hw, hconj⟩ :=
    ldl_diagonalization_data M hM
  have hBn : ∀ i, B i i ≠ 0 :=
    lower_diagonal_entries_ne_zero B hB hdetB
  obtain ⟨A, hA, hAunit, v, hv, hAM⟩ :=
    normalize_lower_diagonalization M B w hB hBn hw hconj
  refine ⟨A, hA, hAunit, v, hv, hAM, ?_⟩
  have hdetA : A.det = 1 := by
    rw [det_eq_prod_of_lower A hA]
    simp [hAunit]
  simpa only [Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, hdetA, one_mul, mul_one] using
    congrArg Matrix.det hAM

theorem conditional_delta (h : ScalarTest) {n : ℕ} {A : Set (Space n)}
    (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) :
    deltaMatrix (eventMatrix A) ≤ 10000 * Real.log (1/(Face.μ n).real A) := by
  obtain ⟨B,hB,h₁,v,hv,he,hd⟩ := unit_ldl _ (event_pos hp)
  exact event_delta_bound h hA hp hB h₁ hv he hd

end Midpoint
