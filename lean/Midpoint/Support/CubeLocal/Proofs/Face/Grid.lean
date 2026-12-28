-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Tests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

/-- Off finitely many coordinate cuts a continuous test has the indicated
directional derivatives. The envelope is only required to be integrable. -/
def GridCheeger (n : ℕ) : Prop :=
  ∀ (s : Finset ℝ) (F G : Space n → ℝ), Continuous F → Integrable G (μ n) →
    Center (fun _ => 1) F →
    (∀ x : Space n, (∀ j, |x j| < 1 ∧ x j ∉ s) →
      ∃ d : Space n, (∀ j, Part F x j (d j)) ∧ len d ≤ G x) →
    (∫ x, |F x| ∂μ n) ≤ 5 * ∫ x, G x ∂μ n

def cuts : Finset ℝ := {Real.sqrt (1-γ), -Real.sqrt (1-γ)}

theorem regular_of_grid {x : Space n} (h : ∀ j, |x j| < 1 ∧ x j ∉ cuts) : Regular x := by
  refine ⟨⟨fun i => (abs_le.mp (h i).1.le).1, fun i => (abs_le.mp (h i).1.le).2⟩,
    fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨hl,hu⟩ := abs_lt.mp (h i).1
    unfold W; nlinarith
  · unfold W
    intro he
    have hs : x i ^ 2 = Real.sqrt (1-γ)^2 := by rw [Real.sq_sqrt (by norm_num [γ])]; linarith
    exact (h i).2 (by simpa [cuts] using sq_eq_sq_iff_eq_or_eq_neg.mp hs)

theorem GridCheeger.base (h : GridCheeger n) : CheegerBase n := by
  intro F G hf hg hm hd
  have H := h cuts F G hf (int hg) hm (fun x hx => by
    simpa using hd x (regular_of_grid hx))
  simpa using H

end Face
end CubeLocal
