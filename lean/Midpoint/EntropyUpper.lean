-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ColumnBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal
namespace Midpoint
variable {n : ℕ} {R : Rect n} {p q : Density n} {F : Field n}

theorem jac_tangent (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (hqp : ∀ x, p x ≤ q x) :
    ∀ᵐ x ∂law p, logJac p F x + Real.log (p x) + n * Real.log (Real.sqrt 12) -
      (∑ i, Real.log (columnCost p F i)) - Real.log (R.mass q) ≤
        (∑ i, expense R p q F i x) - n := by
  have ht := (withDensity_absolutelyContinuous volume
    (fun x => ENNReal.ofReal (p x))).ae_le hF.2.2.1
  filter_upwards [ht,hF.2.2.2.2.1,hp.pos] with x hl hd hx
  have hi (i : Fin n) : Real.log (F.H x i i) - Real.log (p x) +
      Real.log (R.cond q i x) + Real.log (Real.sqrt 12) - Real.log (columnCost p F i) ≤
      expense R p q F i x - 1 := by
    have hc := columnCost_pos hp.cont hp.compact hp.nonneg hp.total hp.inside hF i
    have hh := hd i
    have hm := R.cond_pos hq i x
    have he : 0 < expense R p q F i x := by unfold expense; positivity
    refine le_trans ?_ (Real.log_le_sub_one_of_pos he)
    rw [expense,Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hc.ne',Real.log_div (by positivity) hx.ne',
      Real.log_mul hh.ne' hm.ne']
    exact le_of_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,cond_telescope hq] at hs
  rw [triangular_logJac hx hl hd]
  linarith [Real.log_le_log hx (hqp x)]

theorem upper_error (hp : Carried R p) (hq : SmoothPositive q)
    (hF : Admissible p R.region F) (hqp : ∀ x, p x ≤ q x) {ε : ℝ}
    (he : 0 < ε) (hw : R.mass q ≤ 1+ε) (hi : Integrable (logJac p F) (law p)) :
    (∫ x, logJac p F x ∂law p) - (∑ i, Real.log (columnCost p F i)) ≤
      (entropy p - n * Real.log (Real.sqrt 12)) +
        ε * (1 + ∑ i, columnError p F i / columnCost p F i) := by
  have := hp.prob
  obtain ⟨hj,hl,_⟩ := entropy_log hp.cont hp.compact hp.nonneg
  have hf := expense_bound hp hq hF hqp he hw
  have hg := integrable_finsetSum Finset.univ (fun i _ => (hf i).1)
  have hu := integral_mono_ae (μ := law p)
    ((((hi.add hj).add (integrable_const (n * Real.log (Real.sqrt 12)))).sub
      (integrable_const (∑ i, Real.log (columnCost p F i)))).sub
      (integrable_const (Real.log (R.mass q)))) (hg.sub (integrable_const (n:ℝ)))
      (jac_tangent hp hq hF hqp)
  rw [integral_sub' (((hi.add hj).add (integrable_const _)).sub (integrable_const _))
    (integrable_const _),
      integral_sub' ((hi.add hj).add (integrable_const _)) (integrable_const _),
      integral_add' (hi.add hj) (integrable_const _), integral_add' hi hj,
      integral_sub' hg (integrable_const _),integral_finsetSum _ (fun i _ => (hf i).1),hl] at hu
  simp only [integral_const,probReal_univ,one_smul] at hu
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hf i).2
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hs
  linarith [Real.log_le_sub_one_of_pos (R.mass_pos hq)]

theorem remove_linear_error {a b C : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε * C) : a ≤ b := by
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (h₀.mul_const C).const_add b
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

theorem entropy_upper (hp : Carried R p) (hF : Admissible p R.region F) :
    objective p F ≤ (↑(entropy p - n * Real.log (Real.sqrt 12)) : EReal) := by
  unfold objective
  split
  next hi =>
    apply EReal.coe_le_coe_iff.mpr
    refine remove_linear_error (C := 1+∑ i, columnError p F i / columnCost p F i) ?_
    intro ε he
    obtain ⟨q,hq,hqp,_,hw⟩ := smooth_envelope hp he
    exact upper_error hp hq hF hqp he hw hi
  exact bot_le

end Midpoint
