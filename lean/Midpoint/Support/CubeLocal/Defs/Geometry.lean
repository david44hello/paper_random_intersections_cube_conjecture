-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

def signedPermutation (S : Frame n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ ε : Space n, (∀ i, |ε i| = 1) ∧
    ∀ (x : Space n) (i : Fin n), S x i = ε i * x (σ i)

/-- The induced infinity norm of A minus the identity is its supremum on the cube. -/
def closeFrame (t : ℝ) (A : Frame n) : Prop := ∀ x ∈ cube n, ‖A x - x‖ ≤ 32 * t

def equivariant (K : Set (Space n)) (A : Frame n) : Prop :=
  ∀ S : Frame n, signedPermutation S → S '' K = K → ∀ x, S (A x) = A (S x)

def sandwiched (K : Set (Space n)) (t : ℝ) : Prop :=
  dilate (1 + t)⁻¹ (cube n) ⊆ K ∧ K ⊆ cube n

def defect (K P : Set (Space n)) : ℝ := vol ((K \ P) ∪ (P \ K)) / vol P

/-- Proposition 2.1, including the compatibility with all signed symmetries. -/
def Fitted (C : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (K : Set (Space n)), Body K → ∀ (t : ℝ), 0 < t →
    t ≤ radius n → sandwiched K t →
    ∃ A : Frame n, closeFrame t A ∧ equivariant K A ∧ defect K (A '' cube n) ≤ C * gap (unif K)

end CubeLocal
