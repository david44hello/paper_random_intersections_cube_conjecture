-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Interval
public import Midpoint.Support.CubeLocal.Proofs.Face.Grid

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

/-- Ordinary directional derivatives in the weighted coordinate directions. -/
def d (F : Space n → ℝ) (x : Space n) (j : Fin n) :=
  deriv (fun t => F (line x j t)) 0
def J (F : Space n → ℝ) (x : Space n) := combine (profile (F x)) (len (d F x))

def Free (s : Finset ℝ) (x : Space n) := ∀ i, |x i| < 1 ∧ x i ∉ s
def Diff (s : Finset ℝ) (F : Space n → ℝ) :=
  ∀ x, Free s x → ∀ i, Part F x i (d F x i)

variable {s : Finset ℝ} {F : Space n → ℝ}

theorem md (hc : Continuous F) : Measurable (d F) := by
  apply Measurable.of_eval
  intro i
  have hh : Continuous (Function.uncurry (fun x t => F (line x i t))) := by
    unfold Function.uncurry line ray
    fun_prop
  exact (measurable_deriv_with_param hh).comp (measurable_id.prodMk measurable_const)

theorem mlen (hc : Continuous F) : Measurable (fun x => len (d F x)) :=
  cont_len.measurable.comp (md hc)

theorem int_J (hc : Continuous F) (hb : ∀ x ∈ cube n, F x ∈ Icc (0:ℝ) 1)
    (hi : Integrable (fun x => len (d F x)) (μ n)) : Integrable (J F) (μ n) := by
  have hm : Measurable (J F) := by
    have hv := mlen hc
    unfold J combine profile
    fun_prop
  refine Integrable.mono' ((int (F := fun x => profile (F x))
    (by unfold profile; fun_prop)).add (hi.const_mul c)) hm.aestronglyMeasurable ?_
  filter_upwards [ae_cube n] with x hx
  have hh := combine_le (profile_nn (hb x hx)) (len (d F x))
  rw [Real.norm_eq_abs, J, abs_of_nonneg (combine_nn _ _)]
  simpa only [Pi.add_apply,abs_of_nonneg (len_nn _)] using hh

theorem mean_range (hc : Continuous F) (hb : ∀ x ∈ cube n, F x ∈ Icc (0:ℝ) 1) :
    (∫ x, F x ∂μ n) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae ((ae_cube n).mono fun x hx => (hb x hx).1), ?_⟩
  simpa using mono hc (continuous_const (y := (1:ℝ))) (fun x hx => (hb x hx).2)

theorem ae_free (s : Finset ℝ) : ∀ᵐ t ∂marginal, |t| < 1 ∧ t ∉ s := by
  have : NullSingletonClass marginal := by constructor; intro x; simp [marginal]
  have ha : ∀ᵐ t ∂marginal, t ∉ insert (-1) (insert 1 s : Finset ℝ) :=
    (Finset.finite_toSet _).countable.ae_notMem _
  filter_upwards [aeI,ha] with t ht hn
  simp only [Finset.mem_insert,not_or] at hn
  exact ⟨abs_lt.mpr ⟨ht.1.lt_of_ne (Ne.symm hn.1),ht.2.lt_of_ne hn.2.1⟩,hn.2.2⟩

variable {f : Space (n+1) → ℝ}

theorem joined (hi : Integrable f (μ (n+1))) :
    Integrable (fun p : ℝ × Space n => f (join p.1 p.2)) (marginal.prod (μ n)) := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marginal) 0).symm
  have hh := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  simpa [Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,join,μ]
    using hh

theorem int_joined (hi : Integrable f (μ (n+1))) :
    (∫ x, f x ∂μ (n+1)) = ∫ t, ∫ z, f (join t z) ∂μ n ∂marginal := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marginal) 0).symm
  have hh := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  rw [μ, ← hp.integral_comp']
  refine (integral_prod _ hh).trans ?_
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, join, μ]

theorem join_cube {t : ℝ} {z : Space n} (ht : t ∈ Icc (-1:ℝ) 1) (hz : z ∈ cube n) :
    join t z ∈ cube (n+1) := by
  constructor
  · intro i; cases i using Fin.cases with
    | zero => exact ht.1
    | succ i => simpa [join] using (show -1 ≤ z i from hz.1 i)
  · intro i; cases i using Fin.cases with
    | zero => exact ht.2
    | succ i => simpa [join] using (show z i ≤ 1 from hz.2 i)

theorem join_free {t : ℝ} {z : Space n} (ht : |t| < 1 ∧ t ∉ s) (hz : Free s z) :
    Free s (join t z) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => simpa [join] using hz i

theorem tail_line (t : ℝ) (z : Space n) (i : Fin n) (r : ℝ) :
    join t (line z i r) = line (join t z) i.succ r := by
  ext j
  cases j using Fin.cases <;> simp [join,line,W,ray,e,Pi.single_apply]

theorem tail_d (t : ℝ) (z : Space n) (i : Fin n) :
    d (fun y => f (join t y)) z i = d f (join t z) i.succ := by
  simp only [d,tail_line]

theorem tail_diff (hd : Diff s f) {t : ℝ} (ht : |t| < 1 ∧ t ∉ s) :
    Diff s (fun y => f (join t y)) := by
  intro z hz i
  rw [tail_d]
  unfold Part
  simp only [tail_line]
  exact hd _ (join_free ht hz) i.succ

theorem tail_le (t : ℝ) (z : Space n) :
    len (d (fun y => f (join t y)) z) ≤ len (d f (join t z)) := by
  unfold len sqNorm
  apply Real.sqrt_le_sqrt
  simp only [tail_d,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem tail_int (hc : Continuous f)
    (hi : Integrable (fun x => len (d f x)) (μ (n+1))) :
    ∀ᵐ t ∂marginal, Integrable (fun z => len (d (fun y => f (join t y)) z)) (μ n) := by
  filter_upwards [(joined hi).prod_right_ae] with t ht
  refine ht.mono' (mlen (hc.comp (join_diff t).continuous)).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (len_nn _)]
  exact tail_le _ _

def flux (f : Space (n+1) → ℝ) (t : ℝ) (z : Space n) := coef t * d f (join t z) 0

theorem flux_int (hc : Continuous f)
    (hi : Integrable (fun x => len (d f x)) (μ (n+1))) :
    Integrable (flux f).uncurry (marginal.prod (μ n)) := by
  have hh : Integrable (fun x => d f x 0) (μ (n+1)) := hi.mono'
    (((measurable_pi_apply 0).comp (md hc)).aestronglyMeasurable)
    (Eventually.of_forall fun x => le_len (d f x) 0)
  exact (joined hh).bdd_mul (c := 1) (meas_coef.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun p => coef_le p.1)

end Direct
end Face
end CubeLocal
