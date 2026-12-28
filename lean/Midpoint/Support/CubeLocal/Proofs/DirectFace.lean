-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face
public import Midpoint.Support.CubeLocal.Proofs.Face.Pullback
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Bands

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open scoped NNReal

/-- Direct product estimates on the uniform cube, without a semigroup assumption. -/
theorem gridCheeger (n : ℕ) : GridCheeger n := Direct.grid n

theorem cheegerBase (n : ℕ) : CheegerBase n := (gridCheeger n).base
theorem cheegerSquare (n : ℕ) : CheegerSquare n := (gridCheeger n).square
theorem cheegerClip (n : ℕ) : CheegerClip n := (gridCheeger n).clip

end Face
end CubeLocal
