-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

open MeasureTheory.SignedMeasure in
theorem signed_parts {n : ℕ} (μ ν τ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.MutuallySingular ν) (h₁ : μ.MutuallySingular τ) (h₂ : ν.MutuallySingular τ) :
    ∃ σ : SignedMeasure (Space n), σ.totalVariation.MutuallySingular τ ∧
      σ.totalVariation.real univ = μ.real univ + ν.real univ ∧
      ∀ φ : Space n → ℝ, signedPair σ φ = (∫ x, φ x ∂μ) - ∫ x, φ x ∂ν := by
  let J : JordanDecomposition (Space n) := by
    apply JordanDecomposition.mk (posPart := μ) (negPart := ν)
    assumption
  have hJ : J.toSignedMeasure.toJordanDecomposition = J := by
    simp
  have hpos : J.toSignedMeasure.toJordanDecomposition.posPart = μ :=
    congrArg JordanDecomposition.posPart hJ
  have hneg : J.toSignedMeasure.toJordanDecomposition.negPart = ν :=
    congrArg JordanDecomposition.negPart hJ
  refine ⟨J.toSignedMeasure, ?_⟩
  rw [SignedMeasure.totalVariation, hpos, hneg]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs, hμs, hτs⟩ := h₁
    obtain ⟨t, ht, hνt, hτt⟩ := h₂
    refine ⟨s ∩ t, hs.inter ht, ?_, ?_⟩
    · rw [add_apply, measure_mono_null inter_subset_left hμs,
        measure_mono_null inter_subset_right hνt, add_zero]
    · rw [compl_inter]
      exact measure_union_null hτs hτt
  · rw [Measure.real, add_apply]
    exact ENNReal.toReal_add (measure_ne_top μ univ) (measure_ne_top ν univ)
  · intro φ
    rw [signedPair, hpos, hneg]

end Midpoint
