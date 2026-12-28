-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Limit
public import Midpoint.Support.CubeLocal.Proofs.Face.Variance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open scoped NNReal

/-- Lemma 3.1. The three product L¹ inequalities are explicit inputs.
The estimates, variance, clipping argument and nonsmooth passage are proved here. -/
theorem face_estimates {f : Space n → ℝ} {K : ℝ≥0} {δ : ℝ}
    (hc : ConvexOn ℝ (cube n) f) (hl : LipschitzOnWith K f (cube n)) (ho : Osc f δ)
    (hBase : CheegerBase n) (hSq : CheegerSquare n) (hClip : CheegerClip n) :
    Estimates f δ := by
  obtain ⟨u⟩ := approximate hc hl ho
  exact u.estimates fun k => (u.smooth k).estimates (u.osc k) (variance n) hBase hSq hClip

end Face
end CubeLocal
