-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace
public import Midpoint.Support.CubeLocal.Proofs.Fit.Combine
public import Midpoint.Support.CubeLocal.Paper.Deductions

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

theorem product_estimates (m : ℕ) (_hm : 1 ≤ m) :
    Face.CheegerBase m ∧ Face.CheegerSquare m ∧ Face.CheegerClip m :=
  ⟨Face.cheegerBase m, Face.cheegerSquare m, Face.cheegerClip m⟩

/-- Proposition 2.1 with an explicit absolute constant and all frame conditions. -/
theorem proposition_2_1 : Fitted (16 * 12375000) :=
  Fit.fitted_of_product product_estimates

/-- Theorem 1.1, including strictness away from centered parallelotopes. -/
theorem theorem_1_1 : ∃ c : ℝ, 0 < c ∧ BodyBound c :=
  ⟨_, by norm_num, theorem_1_1_of_fit (by norm_num) proposition_2_1⟩

end CubeLocal
