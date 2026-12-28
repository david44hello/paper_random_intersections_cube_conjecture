-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Conditionals

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint
variable {n : ℕ} {f q : Density n}

theorem along_comm (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin n) (x : Space n) :
    along (along f i) j x = along (along f j) i x := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h := hd.differentiable (by simp) x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  unfold along
  rw [fderiv_clm_apply h (differentiableAt_const _),fderiv_clm_apply h (differentiableAt_const _)]
  simpa using hs (Pi.single j 1) (Pi.single i 1)

theorem along_sub {g : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (i : Fin n) (x : Space n) :
    along (fun x => f x - g x) i x = along f i x - along g i x := by
  unfold along
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem along_const_line (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) (x : Space n)
    (h : ∀ t, f (Function.update x i t) = f x) : along f i x = 0 := by
  have hd := along_line hf i x (x i)
  rw [Function.update_eq_self,funext h] at hd
  exact hd.unique (hasDerivAt_const _ _)

variable (R : Rect n)

/-- The diagonal is the auxiliary density divided by a conditional density. -/
def Rect.diagEntry (q : Density n) (i : Fin n) (x : Space n) := q x / R.cond q i x

theorem Rect.diag_smooth (hq : SmoothPositive q) (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.diagEntry q i) :=
  hq.smooth.div (R.cond_smooth hq i) fun x => (R.cond_pos hq i x).ne'

theorem Rect.diag_pos (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    0 < R.diagEntry q i x := div_pos (hq.pos x) (R.cond_pos hq i x)

theorem Rect.cond_splice (q : Density n) (i : Fin n) (x y : Space n) :
    R.cond q i (splice (i.val+1) x y) = R.cond q i x := by
  have h (k : ℕ) (hk : k ≤ i.val + 1) (z : Space n) :
      splice k (splice (i.val+1) x y) z = splice k x z := by
    ext j
    by_cases hj : j.val < k
    · simp [splice,hj,show j.val < i.val+1 by omega]
    simp [splice,hj]
  simp only [Rect.cond,Rect.marginal,h _ le_rfl,h i.val (Nat.le_succ _)]

theorem Rect.diag_marginal (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    R.marginal (R.diagEntry q i) (i.val+1) x = R.side i * R.marginal q i.val x := by
  unfold Rect.marginal Rect.diagEntry
  simp_rw [R.cond_splice]
  rw [integral_div]
  change R.marginal q (i.val+1) x / R.cond q i x = _
  rw [Rect.cond,div_div_eq_mul_div,mul_div_cancel_left₀ _ (R.mpos hq _ x).ne']
  rfl

/-- Consecutive differences have zero integral in their newest variable. -/
def Rect.step (f : Density n) (j : Fin n) (x : Space n) :=
  R.marginal f j.val x - R.marginal f (j.val+1) x

theorem Rect.step_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.step f j) :=
  (R.marginal_smooth hf _).sub (R.marginal_smooth hf _)

theorem Rect.step_zero (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : Fin n) (x : Space n) :
    (∫ t in R.lo j..R.hi j, R.step f j (Function.update x j t)) = 0 := by
  have hm := R.marginal_next hf.continuous j x
  rw [R.int_ν,div_eq_iff (R.side_pos j).ne'] at hm
  have hc : Continuous (fun u => R.marginal f (j.val+1) (Function.update x j u)) :=
    (R.marginal_smooth hf _).continuous.comp (by fun_prop)
  simp only [Rect.step,R.marginal_update f j.val j le_rfl]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,hm,Rect.side]
  ring

def Rect.correction (f : Density n) (i j : Fin n) :=
  along (primitive (R.lo j) j (R.step f j)) i

theorem Rect.correction_smooth (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.correction f i j) :=
  along_smooth (primitive_smooth (R.step_smooth hf j) _ _) _

theorem Rect.correction_div (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i j : Fin n) (x : Space n) :
    along (R.correction f i j) j x =
      along (R.marginal f j.val) i x - along (R.marginal f (j.val+1)) i x := by
  rw [Rect.correction,along_comm (primitive_smooth (R.step_smooth hf j) _ _),
    show along (primitive (R.lo j) j (R.step f j)) j = R.step f j from
      funext (primitive_along (R.step_smooth hf j) _ _)]
  exact along_sub (R.marginal_smooth hf _) (R.marginal_smooth hf _) i x

theorem Rect.correction_zero (hf : ContDiff ℝ (⊤ : ℕ∞) f) {i j : Fin n} (hij : i ≠ j)
    (x : Space n) (hx : x j = R.lo j ∨ x j = R.hi j) :
    R.correction f i j x = 0 := by
  have hz (y : Space n) (hy : y j = R.lo j ∨ y j = R.hi j) :
      primitive (R.lo j) j (R.step f j) y = 0 := by
    unfold primitive
    rcases hy with h | h
    · rw [h]; simp
    · rw [h]; exact R.step_zero hf j y
  refine along_const_line (primitive_smooth (R.step_smooth hf _) _ _) i x ?_
  intro t
  rw [hz x hx,hz _ (by simpa [Ne.symm hij] using hx)]

def Rect.entry (q : Density n) (i j : Fin n) : Density n :=
  if j < i then 0 else if j = i then R.diagEntry q i else
    R.correction (R.diagEntry q i) i j

theorem Rect.entry_smooth (hq : SmoothPositive q) (i j : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (R.entry q i j) := by
  unfold Rect.entry
  split_ifs
  · exact contDiff_const
  · exact R.diag_smooth hq _
  · exact R.correction_smooth (R.diag_smooth hq _) _ _

theorem Rect.entry_diag (q : Density n) (i : Fin n) : R.entry q i i = R.diagEntry q i := by
  simp [Rect.entry]

theorem Rect.entry_boundary (hq : SmoothPositive q) {i j : Fin n} (hij : j ≠ i)
    (x : Space n) (hx : x j = R.lo j ∨ x j = R.hi j) : R.entry q i j x = 0 := by
  unfold Rect.entry
  split_ifs
  · rfl
  · exact R.correction_zero (R.diag_smooth hq i) hij.symm x hx

theorem Rect.along_marginal_zero (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n)
    (k : ℕ) (hk : k ≤ i.val) (x : Space n) :
    along (R.marginal f k) i x = 0 :=
  along_const_line (R.marginal_smooth hf k) i x (R.marginal_update f k i hk x)

theorem Rect.entry_div (hq : SmoothPositive q) (i j : Fin n) (x : Space n) :
    along (R.entry q i j) j x =
      (if j = i then along (R.diagEntry q i) i x else 0) +
      (along (R.marginal (R.diagEntry q i) j.val) i x -
        along (R.marginal (R.diagEntry q i) (j.val+1)) i x) := by
  have hd := R.diag_smooth hq i
  rcases lt_trichotomy j i with h | h | h
  · rw [Rect.entry,ite_eq_left h,ite_eq_right h.ne,
      R.along_marginal_zero hd i _ h.le,R.along_marginal_zero hd i _ h]
    simp [along]
  · subst j
    have he : along (R.marginal (R.diagEntry q i) (i.val+1)) i x = 0 := by
      apply along_const_line (R.marginal_smooth hd _)
      intro t
      rw [R.diag_marginal hq,R.diag_marginal hq,R.marginal_update _ _ _ le_rfl]
    rw [R.entry_diag,ite_eq_left rfl,he,R.along_marginal_zero hd i _ le_rfl]
    ring
  · rw [Rect.entry,ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_right h.ne',zero_add]
    exact R.correction_div hd i j x

theorem Rect.div_zero (hq : SmoothPositive q) (i : Fin n) (x : Space n) :
    ∑ j, along (R.entry q i j) j x = 0 := by
  let F := fun k => along (R.marginal (R.diagEntry q i) k) i x
  have he : (∑ j : Fin n, (F j.val - F (j.val+1))) = F 0 - F n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => F j - F (j+1)),Finset.sum_range_sub']
  simp_rw [R.entry_div hq]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i),he]
  have hh : R.marginal (R.diagEntry q i) n = R.diagEntry q i := funext (R.marginal_full _)
  unfold F
  rw [hh,R.along_marginal_zero (R.diag_smooth hq i) i _ (Nat.zero_le _)]
  ring

end Midpoint
