-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Outer
public import Midpoint.Support.CubeLocal.Proofs.Face.TestClip

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

theorem Clip.absorption (k : Clip n) (hC : CheegerClip n)
    (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (1 - 80 * γ) * (∫ x, ∑ i, k.A x i ∂μ n) ≤ 90000 * ∫ x, trH k.f x ∂μ n := by
  linarith [k.faceerror hC hm, k.faceouter]

variable {f : Space n → ℝ}

theorem Smooth.clipped (h : Smooth f) (hC : CheegerClip n) (m : Space n)
    (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v f m x i)) :
    (∫ x, len (fun i => a x i * v f m x i) ∂μ n) ≤ (9000000/23) * L f := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let k : Clip n := ⟨f,m,ε,hε,h⟩
  have hh := k.absorption hC hm
  have hq := mono (F := fun x => len (k.q x)) (G := fun x => (∑ i, k.A x i) + ε)
    (by fun_prop) (by fun_prop) (fun x _ => k.approx x)
  rw [integral_add (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hq
  rw [k.smooth.trace] at hh
  change (∫ x, len (k.q x) ∂μ n) ≤ (9000000 / 23) * L k.f + ε
  unfold γ at hh
  linarith

end Face
end CubeLocal
