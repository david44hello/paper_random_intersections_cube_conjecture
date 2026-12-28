-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorUniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b : ℕ} {F : Cuts n m}

def cutS (k b : ℕ) := sparseConstant (cutK k b) (cutB k b)
def cutPenalty (k b : ℕ) : ℝ := 40*cutK k b+2
def cutDepthPrice (k b : ℕ) := (cutPenalty k b + cutS k b*(2*cutD k b))*cutU k b
def cutPowerPrice (k b : ℕ) := cutS k b*cutA k b

theorem cutDepthPrice_nn (k b : ℕ) : 0 ≤ cutDepthPrice k b := by
  have hs : 0 < cutS k b := sparseConstant_pos _ _
  unfold cutDepthPrice cutPenalty cutD cutU
  positivity

theorem cutPowerPrice_pos (k b : ℕ) : 0 < cutPowerPrice k b := by
  have hs : 0 < cutS k b := sparseConstant_pos _ _
  unfold cutPowerPrice cutA cutD
  positivity

theorem Degree.local_sum_lower {ι : Type} [Fintype ι] {E : EventList n ι} (h : Degree E k b)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ {u : ℝ}, |u| ≤ 1 → |g u| ≤ 20) (a : ι) :
    -(20*(k:ℝ))*E.prob a ≤ E.localSum g a := by
  have hu (i : Fin n) : -20 * E.prob a ≤ ∫ x in E.fail a, g (x i) ∂Face.μ n := by
    have hh : (∫ _ in E.fail a, (-20:ℝ) ∂Face.μ n) ≤ ∫ x in E.fail a, g (x i) ∂Face.μ n := by
      refine integral_mono_ae (integrable_const _)
        (Face.int (hg.comp (continuous_apply i))).integrableOn ?_
      filter_upwards [ae_restrict_of_ae (Face.ae_cube n)] with x hx
      exact (abs_le.mp (hb (cube_mem.mp hx i))).1
    rwa [setIntegral_const,smul_eq_mul,mul_comm,← EventList.prob] at hh
  refine le_trans ?_ (Finset.sum_le_sum (s := E.site a) fun i _ => hu i)
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((E.site a).card:ℝ) ≤ k := by exact_mod_cast h.size a
  linarith only [mul_le_mul_of_nonneg_right hc (E.prob_nonneg a)]

theorem Cuts.sparse.residual_score (h : F.sparse k b) (e : Fin m) :
    let R := (Face.μ n).real (F.rest e)
    (-cutPenalty k b*R ≤ h.events.localSum momentTerm (.inr e)-2*h.events.prob (.inr e)) ∧
    -cutPenalty k b*R ≤ 2*h.events.localSum W (.inr e) := by
  let a : Fin n ⊕ Fin m := .inr e
  have hd : Degree h.events (cutK k b) (cutB k b) := h.degree
  have ht := hd.local_sum_lower momentTerm_cont moment_twenty a
  have hw := hd.local_sum_lower weight_continuous W_twenty a
  have hn := h.events.prob_nonneg a
  have hn' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (cutK k b)) hn
  change (-cutPenalty k b*h.events.prob a ≤ h.events.localSum momentTerm a-2*h.events.prob a) ∧
    -cutPenalty k b*h.events.prob a ≤ 2*h.events.localSum W a
  unfold cutPenalty
  constructor <;> linarith

theorem Cuts.sparse.total_cost (h : F.sparse k b) (hz : CutCharges F k b) :
    cutPenalty k b*(∑ e, (Face.μ n).real (F.rest e)) + cutS k b*h.events.lossCost ≤
      cutDepthPrice k b*(∑ i, F.peakDepth i) +
        cutPowerPrice k b*(∑ e, F.fraction e^(3/2:ℝ)) := by
  have hs : 0 < cutS k b := sparseConstant_pos _ _
  have hn : 0 ≤ cutPenalty k b + cutS k b*(2*cutD k b) := by unfold cutPenalty cutD; positivity
  unfold cutDepthPrice cutPowerPrice
  linarith only [mul_le_mul_of_nonneg_left h.loss_cost hs.le,mul_le_mul_of_nonneg_left hz.rest hn]

theorem Cuts.sparse.bounds (h : F.sparse k b) (hn : 0 < n) {ε c t : ℝ}
    (ht : 0 ≤ t) (hsmall : (b:ℝ)*t < ε) (hc : 0 < c) (hp : ∀ e, F.fraction e ≤ t)
    (hs : ∀ d ≤ cutK k b, SectorBounds d (cutDepthPrice k b) ε c)
    (hz : CutCharges F k b) (hr : SparseRegime h.events (cutK k b) (cutB k b)) :
    let P := cutPowerPrice k b*(∑ e, F.fraction e^(3/2:ℝ))
    (c*(∑ i, F.peakMass i) - P ≤ G F.body) ∧
    c*(∑ i, sparseRate (F.peakMass i)) - P ≤ deficit F.body := by
  have hB : Body h.events.body := by rw [h.same_body]; exact h.body
  have hd := hr.direct_event_bound hB
  have hw := hr.deficit_event_bound hn hB
  rw [h.same_body,Fintype.sum_sum_type] at hd
  rw [h.same_body,Fintype.sum_sum_type,mul_add] at hw
  have ha (i) := h.peak_bounds ht hsmall hp hs i
  have ha' (i) : c * sparseRate (F.peakMass i) + cutDepthPrice k b*F.peakDepth i ≤
      2 * h.events.localSum W (.inl i) := by
    have hu := (ha i).2
    have hh := mul_nonneg hc.le (rate_nn (F.peakMass_nn i) (F.peakMass_le i))
    have hv := mul_nonneg (cutDepthPrice_nn k b) (F.peakDepth_nn i)
    linarith only [hu,hh,hv]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (ha i).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha' i
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun e _ => (h.residual_score e).1
  have h₄ := Finset.sum_le_sum (s := Finset.univ) fun e _ => (h.residual_score e).2
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h₁ h₂ h₃ h₄
  have hcost := h.total_cost hz
  unfold cutS at hcost
  dsimp only
  constructor
  · linarith only [hd,hcost,h₁,h₃]
  linarith only [hw,hcost,h₂,h₄]

end Midpoint
