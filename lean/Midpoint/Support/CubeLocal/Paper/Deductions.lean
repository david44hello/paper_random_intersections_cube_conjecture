-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Body
public import Midpoint.Support.CubeLocal.Defs.Basic
public import Midpoint.Support.CubeLocal.Proofs.BMCompact
public import Midpoint.Support.CubeLocal.Proofs.Basic
public import Midpoint.Support.CubeLocal.Proofs.CubeMoments
public import Midpoint.Support.CubeLocal.Proofs.Frame
public import Midpoint.Support.CubeLocal.Proofs.Overlap
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Covariance
public import Midpoint.Support.CubeLocal.Proofs.UniformBody

@[expose] public section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- Reduction of Theorem 1.1, including equality, to Proposition 2.1. -/
theorem theorem_1_1_of_fit {C : ℝ} (hC : 0 < C) (h : Fitted C) : BodyBound C⁻¹ :=
  body_of_fit hC h

end CubeLocal
