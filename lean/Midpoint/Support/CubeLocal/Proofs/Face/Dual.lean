-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Grid
public import Midpoint.Support.CubeLocal.Proofs.Face.Variance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

theorem ae_grid (s : Finset ℝ) :
    ∀ᵐ x ∂μ n, ∀ j, |x j| < 1 ∧ x j ∉ s := by
  have : NullSingletonClass marginal := by
    constructor
    intro x
    simp [marginal]
  have ha : ∀ᵐ x ∂μ n, ∀ j, ∀ a ∈ insert (-1) (insert 1 s), x j ≠ a := by
    rw [μ]
    apply ae_all_iff.mpr
    intro j
    exact (ae_ball_iff (Finset.countable_toSet _)).mpr
      (fun a _ => Measure.ae_eval_ne (fun _ : Fin n => marginal) j a)
  filter_upwards [ha,ae_cube n] with x hx hu
  intro j
  have hh := hx j
  simp only [Finset.mem_insert, forall_eq_or_imp] at hh
  refine ⟨abs_lt.mpr ⟨lt_of_le_of_ne (hu.1 j) hh.1.symm,
    lt_of_le_of_ne (hu.2 j) hh.2.1⟩, fun h => hh.2.2 _ h rfl⟩

def Controlled (s : Finset ℝ) (F G : Space n → ℝ) : Prop :=
  ∀ x : Space n, (∀ j, |x j| < 1 ∧ x j ∉ s) →
    ∃ d : Space n, (∀ j, Part F x j (d j)) ∧ len d ≤ G x

end Face
end CubeLocal
