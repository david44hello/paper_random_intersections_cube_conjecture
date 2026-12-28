-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Geometry
public import Midpoint.Support.CubeLocal.Proofs.Face.Base

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

namespace Fit

variable {m n : ℕ}

def theta (i : Fin (m+1)) (z : Space m) : Space (m+1) := i.insertNth 1 z

def posFace (K : Set (Space (m+1))) (B : Mat (m+1)) (i : Fin (m+1)) (z : Space m) :=
  gauge K ((1 + B).mulVec (theta i z)) - 1

def remainder (K : Set (Space (m+1))) (B : Mat (m+1)) (i : Fin (m+1)) (z : Space m) :=
  gauge K ((1 + B).mulVec (theta i z)) - (1 + B).mulVec (theta i z) i

def mean (g : Density m) : ℝ := ∫ z, g z ∂Face.μ m

def slope (g : Density m) (j : Fin m) : ℝ :=
  15 / 2 * mean (fun z => z j * Face.W z j * g z)

def update (K : Set (Space (m+1))) (B : Mat (m+1)) : Mat (m+1) :=
  Matrix.of fun i => i.insertNth (-mean (remainder K B i)) (fun j => -slope (remainder K B i) j)

def smallRows (t : ℝ) (B : Mat n) : Prop := ∀ i, (∑ j, |B i j|) ≤ 32 * t

def respects (K : Set (Space n)) (B : Mat n) : Prop :=
  ∀ S : Frame n, signedPermutation S → S '' K = K → ∀ x, S (B.mulVec x) = B.mulVec (S x)

def domain (K : Set (Space n)) (t : ℝ) := {B : Mat n | smallRows t B ∧ respects K B}

def centered (f : Density m) : Prop := mean f = 0 ∧ ∀ i, Face.β f i = 0

def normalized (K : Set (Space (m+1))) (A : Frame (m+1)) (t : ℝ) : Prop :=
  closeFrame t A ∧ equivariant K A ∧ ∀ i : Fin (m+1),
    let f : Density m := fun z => gauge K (A (theta i z)) - 1
    centered f ∧ ∀ z ∈ cube m, |f z| ≤ 34 * t

end Fit
end CubeLocal
