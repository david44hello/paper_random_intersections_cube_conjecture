-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Isolation
public import Midpoint.Support.CubeLocal.Paper.Body

@[expose] public section
noncomputable section
open CubeLocal

namespace Midpoint

/-- For a body between homothetic boxes with ratio 1 + 10⁻⁶/n, equality
in the local slicing inequality already forces it to be a parallelepiped. -/
theorem box_isolation (n : ℕ) (hn : 2 ≤ n) : BoxIsolation n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 1 < 1 + radius n := lt_add_of_pos_right _ (by unfold radius; positivity)
  refine ⟨_,hr,?_⟩
  intro H hH hg T hi ho
  have hbm : bm H ≤ 1 + radius n := by
    refine csInf_le ⟨1, fun _ h => h.1⟩ ⟨hr.le,T,hi,ho⟩
  obtain ⟨_,_,h⟩ := CubeLocal.theorem_1_1
  rw [G_eq_gap hH] at hg
  exact (h n hn H hH hbm).2.2.mp (hH.gap_eq_zero.mp hg)

/-- Theorem 3.1. In each fixed dimension at least two, the cube inequality
with equality cases is equivalent to weak comparison at the global minimizers. -/
theorem rigidity : Rigidity := rigidity_of_isolation box_isolation

end Midpoint
