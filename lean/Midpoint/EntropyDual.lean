-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.FieldPairing
public import Midpoint.EntropyUpper

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint
variable {n : ℕ} {R : Rect n} {p q : Density n} {F : Field n}

theorem witness_log (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (he : F.H = R.Hfield q) :
    logJac p F =ᵐ[law p] fun x =>
      (n-1:ℝ) * Real.log (q x) + Real.log (R.mass q) - n * Real.log (p x) := by
  have ht := (withDensity_absolutelyContinuous volume
    (fun x => ENNReal.ofReal (p x))).ae_le hF.2.2.1
  filter_upwards [hp.pos,hp.ae_mem,ht,hF.2.2.2.2.1] with x hx hx' hl hd
  have hh (i : Fin n) : Real.log (F.H x i i) = Real.log (q x) - Real.log (R.cond q i x) := by
    rw [he]
    change Real.log (R.region.indicator (R.entry q i i) x) = _
    rw [indicator_of_mem hx',R.entry_diag,Rect.diagEntry,
      Real.log_div (hq.pos x).ne' (R.cond_pos hq i x).ne']
  rw [triangular_logJac hx hl hd]
  simp_rw [hh]
  rw [Finset.sum_sub_distrib,cond_telescope hq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem witness_int (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (he : F.H = R.Hfield q) :
    Integrable (logJac p F) (law p) := by
  have := hp.prob
  have hc : Continuous (fun x => Real.log (q x)) := hq.smooth.continuous.log
    (fun x => (hq.pos x).ne')
  obtain ⟨C,hC⟩ := (show IsCompact R.region from isCompact_Icc).exists_bound_of_continuousOn
    hc.continuousOn
  have hq' : Integrable (fun x => Real.log (q x)) (law p) :=
    Integrable.of_bound hc.aestronglyMeasurable C (hp.ae_mem.mono fun _ hx => hC _ hx)
  have hp' := (entropy_log hp.cont hp.compact hp.nonneg).1
  exact (((hq'.const_mul (n-1:ℝ)).add (integrable_const _)).sub
    (hp'.const_mul (n:ℝ))).congr (witness_log hp hq hF he).symm

theorem witness_lower (hn : 1 ≤ n) (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (he : F.H = R.Hfield q) (hqp : ∀ x, p x ≤ q x) :
    entropy p + Real.log (R.mass q) ≤ ∫ x, logJac p F x ∂law p := by
  have := hp.prob
  obtain ⟨hi,hl,_⟩ := entropy_log hp.cont hp.compact hp.nonneg
  have h : (∫ x, -Real.log (p x) + Real.log (R.mass q) ∂law p) ≤
      ∫ x, logJac p F x ∂law p := by
    refine integral_mono_ae (hi.neg.add (integrable_const _)) (witness_int hp hq hF he) ?_
    filter_upwards [witness_log hp hq hF he,hp.pos] with x hx hx'
    change -Real.log (p x) + Real.log (R.mass q) ≤ logJac p F x
    rw [hx]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hx' (hqp x)) (sub_nonneg.mpr hn')]
  rw [integral_add (f := fun x => -Real.log (p x)) hi.neg (integrable_const _),
    integral_neg,hl,neg_neg,integral_const,probReal_univ,one_smul] at h
  exact h

theorem witness_approx (hn : 1 ≤ n) (hp : Carried R p) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Field n, Admissible p R.region F ∧
      ((↑(entropy p - n * Real.log (Real.sqrt 12) - n*ε)) : EReal) ≤ objective p F := by
  obtain ⟨q,hq,hqp,hw,hw'⟩ := smooth_envelope hp hε
  obtain ⟨F,hF,he,hc⟩ := R.witness hp hq
  refine ⟨F,hF,?_⟩
  rw [objective,ite_eq_left (witness_int hp hq hF he),EReal.coe_le_coe_iff]
  simp_rw [hc]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Real.log_mul (by positivity) (R.mass_pos hq).ne']
  have hl : Real.log (R.mass q) ≤ ε :=
    (Real.log_le_sub_one_of_pos (R.mass_pos hq)).trans (by linarith)
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n),
    witness_lower hn hp hq hF he hqp,Real.log_nonneg hw]

theorem entropy_lub (hn : 1 ≤ n) (hp : Carried R p) :
    IsLUB {v : EReal | ∃ F : Field n, Admissible p R.region F ∧ v = objective p F}
        (↑(entropy p - (n:ℝ)*Real.log (Real.sqrt 12)) : EReal) := by
  constructor
  · rintro _ ⟨F,hF,rfl⟩
    exact entropy_upper hp hF
  intro b hb
  let a := entropy p - (n:ℝ)*Real.log (Real.sqrt 12)
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := a)).sub (h₀.const_mul (n:ℝ))
  rw [mul_zero,sub_zero] at ht
  refine le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨F,hF,h⟩ := witness_approx hn hp (show 0 < ε from hε)
  exact h.trans (hb ⟨F,hF,rfl⟩)

/-- Theorem 4.1. The triangular variational formula with the full singular cost. -/
theorem entropy_dual : EntropyDual := by
  apply entropyDual_of_isLUB
  intro n hn p a b hc hs h₀ hm ht
  let R : Rect n := ⟨a,b,Rect.nondegenerate hm ht⟩
  exact entropy_lub hn (show Carried R p from ⟨hc,hs,h₀,hm,ht⟩)

end Midpoint
