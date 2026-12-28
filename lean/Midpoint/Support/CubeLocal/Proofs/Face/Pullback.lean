-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Pull
public import Midpoint.Support.CubeLocal.Proofs.Face.Weights
public import Midpoint.Support.CubeLocal.Proofs.Face.Cheeger

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

theorem GridCheeger.square (h : GridCheeger n) : CheegerSquare n := by
  intro i
  simpa only [mul_one] using! squareMap.transfer h i

theorem GridCheeger.clip (h : GridCheeger n) : CheegerClip n := by
  obtain ⟨m⟩ := clip_map
  intro i
  simpa only [show (5:ℝ)*2 = 10 by norm_num] using! m.transfer h i

end Face
end CubeLocal
