-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnPositive
public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint

theorem triangular_logJac {n : ℕ} {p : Density n} {F : Field n} {x : Space n}
    (hx : 0 < p x) (hl : ∀ i j, i < j → F.H x i j = 0)
    (hd : ∀ i, 0 < F.H x i i) :
    logJac p F x = (∑ i, Real.log (F.H x i i)) - n * Real.log (p x) := by
  have hdet : (F.H x).det = ∏ i, F.H x i i := by
    apply Matrix.det_of_isLowerTriangular
    intro i j hij
    exact hl _ _ hij
  have hprod : 0 < ∏ i, F.H x i i :=
    Finset.prod_pos fun i _ => hd i
  rw [logJac, Matrix.det_smul, Fintype.card_fin, hdet,
    Real.log_mul (pow_ne_zero n (inv_ne_zero hx.ne')) hprod.ne',
    Real.log_pow, Real.log_inv, Real.log_prod (fun i _ => (hd i).ne')]
  ring

end Midpoint
