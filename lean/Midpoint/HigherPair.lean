-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.TwentiethMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def qHigh : ℝ := 20/19

theorem qHigh_pos : 0 < qHigh := by norm_num [qHigh]

theorem pairPower {f : ℝ → ℝ} (hf : UnitTest f) (q : ℝ) :
    (∫ z, f z.1 ^ q ∂paired) = ∫ x, f x ^ q ∂Face.marginal :=
  transfer measurePreserving_fst (hf.meas.pow_const _)

theorem high_scalar {f g : ℝ → ℝ} (hf : UnitTest f) (hg : UnitTest g) (hs : ∀ t, g (-t) = g t) :
    (∫ z, f z.1 * frontAvg g (scalarMid z) ∂paired) ≤
      (∫ z, f z.1 ^ qHigh ∂paired) ^ qHigh⁻¹ *
      (∫ z, g z.1 ^ (2:ℝ) ∂paired) ^ (2:ℝ)⁻¹ := by
  have hh := twoStep_unit hg
  have hp : Real.HolderConjugate qHigh 20 :=
    ⟨by norm_num [qHigh],by norm_num [qHigh],by norm_num [qHigh]⟩
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Face.marginal) hp
    (f := f) (g := twoStep g) (ae_of_all _ hf.lo) (ae_of_all _ hh.lo)
    (MemLp.of_bound hf.meas.aestronglyMeasurable 1
      (ae_of_all _ fun t => by simpa using hf.abs t))
    (MemLp.of_bound hh.meas.aestronglyMeasurable 1
      (ae_of_all _ fun t => by simpa using hh.abs t))
  have hi := (hf.comp measurable_fst).mul ((front_unit hg).comp
    (show Measurable scalarMid by unfold scalarMid; fun_prop))
  have he : (∫ z, f z.1 * frontAvg g (scalarMid z) ∂paired) =
      ∫ x, f x * twoStep g x ∂Face.marginal := by
    rw [paired,integral_prod _ hi.int]
    simp_rw [integral_const_mul]
    rfl
  rw [he, pairPower hf, pairPower hg]
  simp_rw [Real.rpow_two]
  simp_rw [one_div,show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hl
  apply hl.trans
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _) _)
  have hn : 0 ≤ ∫ t, g t ^ 2 ∂Face.marginal := integral_nonneg fun _ => sq_nonneg _
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (hh.lo _) _)
    (twoStep_twentieth hg hs) (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hn]
  norm_num

variable {n : ℕ}

/-- The one-coordinate split of the auxiliary endpoint average. -/
theorem unit_cons_integral {f : Density (n+1)} (hf : UnitTest f) :
    (∫ z, f z ∂Face.μ (n+1)) = ∫ v, ∫ u, f (Fin.cons u v) ∂Face.marginal ∂Face.μ n := by
  have hp : MeasurePreserving (fun q : ℝ × Space n => (Fin.cons q.1 q.2 : Space (n+1)))
      (Face.marginal.prod (Face.μ n)) (Face.μ (n+1)) := by
    have he : (fun q : ℝ × Space n => (Fin.cons q.1 q.2 : Space (n+1))) =
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
      funext q
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    rw [he]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Face.marginal) 0).symm
  exact (transfer hp hf.meas).symm.trans (integral_prod_symm _ (hf.comp hp.measurable).int)

theorem midpoint_cons {g : Density (n+1)} (hg : UnitTest g) (s : ℝ) (w : Space n) :
    midpointAverage g (Fin.cons s w) =
      ∫ v, frontAvg (fun t => g (Fin.cons t (w+offset w v))) s ∂Face.μ n := by
  have hm : Measurable (fun z : Space (n+1) => Fin.cons s w + offset (Fin.cons s w) z) :=
    by unfold offset; fun_prop
  rw [midpointAverage,unit_cons_integral (hg.comp hm)]
  have he (u : ℝ) (v : Space n) :
      Fin.cons s w + offset (Fin.cons s w) (Fin.cons u v) =
        (Fin.cons (s+(1-|s|)*u) (w+offset w v) : Space (n+1)) := by
    ext i
    cases i using Fin.cases <;> simp [offset]
  simp_rw [he]
  rfl

theorem high_cons {f g : Density (n+1)} (hf : UnitTest f) (hg : UnitTest g)
    (hs : SignTest g) (p : Space n × Space n) :
    (∫ z, f (extendPair z p).1 * midpointAverage g (mid (extendPair z p)) ∂paired) ≤
      sectionNorm Prod.fst qHigh f p.1 * midpointAverage (sectionNorm Prod.fst 2 g) (mid p) := by
  let X := fun v => mid p + offset (mid p) v
  let F := fun u : ℝ => f (Fin.cons u p.1)
  let G := fun v u => g (Fin.cons u (X v))
  have hF : UnitTest F := hf.comp (cons_meas measurable_id measurable_const)
  have hG (v) : UnitTest (G v) := hg.comp (cons_meas measurable_id measurable_const)
  let H := fun (z : ℝ × ℝ) (v : Space n) => F z.1 * frontAvg (G v) (scalarMid z)
  have hm : Measurable (fun q : ((ℝ × ℝ) × Space n) × ℝ =>
      (Fin.cons (scalarMid q.1.1 + (1-|scalarMid q.1.1|)*q.2) (X q.1.2) : Space (n+1))) := by
    unfold scalarMid X offset
    apply cons_meas <;> fun_prop
  have hH : UnitTest (Function.uncurry H) :=
    (hF.comp (measurable_fst.comp measurable_fst)).mul ((hg.comp hm).avg (μ := Face.marginal))
  have hi : Integrable (Function.uncurry H) (paired.prod (Face.μ n)) := hH.int
  simp_rw [mid_cons,midpoint_cons hg,← integral_const_mul]
  change (∫ z, ∫ v, H z v ∂Face.μ n ∂paired) ≤ _
  rw [integral_integral_swap hi,midpointAverage,← integral_const_mul]
  have hj := sectionNorm_unit measurable_fst (by norm_num : (0:ℝ) < 2) hg
  have hx : Measurable X := by unfold X offset; fun_prop
  refine integral_mono hi.integral_prod_right ((hj.comp hx).int.const_mul _) ?_
  intro v
  exact high_scalar hF (hG v) (cons_sign hs _)

def HigherPair (n : ℕ) : Prop :=
  ∀ f g : Density n, UnitTest f → UnitTest g → SignTest g →
    (∫ z, f z.1 * midpointAverage g (mid z) ∂onPair n) ≤
    (∫ z, f z.1 ^ qHigh ∂onPair n) ^ qHigh⁻¹ *
    (∫ z, g z.1 ^ (2:ℝ) ∂onPair n) ^ (2:ℝ)⁻¹

theorem higher_pair (n : ℕ) : HigherPair n := by
  induction n with
  | zero =>
    intro f g hf hg _
    have hu (z : Space 0 × Space 0) : f z.1 = f 0 := congrArg f (Subsingleton.elim _ _)
    have hv (z : Space 0 × Space 0) : g z.1 = g 0 := congrArg g (Subsingleton.elim _ _)
    have hw (z : Space 0 × Space 0) : midpointAverage g (mid z) = g 0 := by
      have h (x : Space 0) : g x = g 0 := congrArg g (Subsingleton.elim _ _)
      simp [midpointAverage,h]
    simp_rw [hu,hv,hw]
    simp only [integral_const,probReal_univ,one_smul,← Real.rpow_mul (hf.lo _),
      ← Real.rpow_mul (hg.lo _),mul_inv_cancel₀ qHigh_pos.ne',
      mul_inv_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),Real.rpow_one,le_refl]
  | succ n ih =>
    intro f g hf hg hs
    have h₂ : (0:ℝ) < 2 := by norm_num
    have hf' := sectionNorm_unit measurable_fst qHigh_pos hf
    have hg' := sectionNorm_unit measurable_fst h₂ hg
    have h' := ih _ _ hf' hg' (sectionNorm_sign hs)
    have hf₁ := hf.comp (measurable_fst (β := Space (n+1)))
    have hg₁ := hg.comp (measurable_fst (β := Space (n+1)))
    have ht := (unit_average hg).comp mid_continuous.measurable
    rw [test_split (hf₁.mul ht), test_split (hf₁.rpow qHigh_pos.le), test_split (hg₁.rpow h₂.le)]
    refine le_trans ?_ (by
      simp_rw [sectionNorm_power qHigh_pos hf,sectionNorm_power h₂ hg] at h'
      exact h')
    apply integral_mono_of_nonneg _ ((hf'.comp measurable_fst).mul
      ((unit_average hg').comp mid_continuous.measurable)).int
    · exact ae_of_all _ fun p => high_cons hf hg hs p
    exact ae_of_all _ fun p => integral_nonneg fun z => mul_nonneg (hf.lo _) (ht.lo _)

end Midpoint
