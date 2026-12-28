-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairNorm
public import Midpoint.ConsPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {even : Prop} {q : ℝ}

theorem mid_cons (z : ℝ × ℝ) (p : Space n × Space n) :
    mid (extendPair z p) = Fin.cons (scalarMid z) (mid p) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [mid,extendPair,scalarMid]; ring
  | succ i => simp [mid,extendPair,mul_add]

theorem test_split {F : Space (n+1) × Space (n+1) → ℝ} (hF : UnitTest F) :
    (∫ p, F p ∂onPair (n+1)) =
      ∫ p, ∫ z, F (extendPair z p) ∂paired ∂onPair n :=
  cons_pair_integral hF.meas hF.abs

theorem scalar_cons (h : ScalarNorm q even)
    {f g : Density (n+1)} (hf : UnitTest f) (hg : UnitTest g)
    (hs : even → SignTest g) (p : Space n × Space n) :
    (∫ z, f (extendPair z p).1 * g (mid (extendPair z p)) ∂paired) ≤
      sectionNorm Prod.fst q f p.1 * sectionNorm scalarMid 2 g (mid p) := by
  simp_rw [mid_cons]
  exact h (fun t => f (Fin.cons t p.1)) (fun t => g (Fin.cons t (mid p)))
    (hf.comp (cons_meas measurable_id measurable_const))
    (hg.comp (cons_meas measurable_id measurable_const))
    (fun e => cons_sign (hs e) _)

theorem pair_succ (hq : 0 < q) (h : ScalarNorm q even)
    (ih : PairNorm n q even) : PairNorm (n+1) q even := by
  intro f g hf hg hs
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hf' := sectionNorm_unit measurable_fst hq hf
  have hg' := sectionNorm_unit (show Measurable scalarMid by unfold scalarMid; fun_prop) h₂ hg
  have h' := ih _ _ hf' hg' fun e => sectionNorm_sign (hs e)
  have hf₁ := hf.comp (measurable_fst (β := Space (n+1)))
  have hg₁ := hg.comp mid_continuous.measurable
  rw [test_split (hf₁.mul hg₁), test_split (hf₁.rpow hq.le), test_split (hg₁.rpow h₂.le)]
  refine le_trans ?_ (by
    simp_rw [sectionNorm_power hq hf,sectionNorm_power h₂ hg] at h'
    simp_rw [mid_cons]
    exact h')
  apply integral_mono_of_nonneg _ ((hf'.comp measurable_fst).mul
    (hg'.comp mid_continuous.measurable)).int
  · exact ae_of_all _ fun p => scalar_cons h hf hg hs p
  exact ae_of_all _ fun p => integral_nonneg fun z => mul_nonneg (hf.lo _) (hg.lo _)

theorem pair_tensor (hq : 0 < q) (h : ScalarNorm q even) (n : ℕ) : PairNorm n q even := by
  induction n with
  | zero => exact pair_zero hq even
  | succ n ih => exact pair_succ hq h ih

end Midpoint
