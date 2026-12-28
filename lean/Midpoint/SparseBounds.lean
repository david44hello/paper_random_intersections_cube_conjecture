-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CutBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped Topology
variable {k b : ℕ}

theorem rate_absorb {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {p : ℝ} (hp : 0 ≤ p)
    (ht : p ≤ (c/C)^2) (he : p ≤ Real.exp (1-C/c)) :
    C*p^(3/2:ℝ) ≤ c*p ∧ C*p^(3/2:ℝ) ≤ c*sparseRate p := by
  rcases hp.eq_or_lt with hz|h
  · rw [← hz]; norm_num [sparseRate,L]
  constructor
  · have hr := Real.sqrt_le_sqrt ht
    rw [Real.sqrt_sq (by positivity),le_div_iff₀ hC,mul_comm] at hr
    rw [show p^(3/2:ℝ) = Real.sqrt p*p by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add_one h.ne',show (1:ℝ)/2+1=3/2 by ring],← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr hp
  have hl := Real.log_le_log h he
  rw [Real.log_exp] at hl
  have hL : C/c ≤ L p := by
    rw [L,ite_eq_right h.ne',Real.log_div (Real.exp_pos _).ne' h.ne',Real.log_exp]
    linarith
  rw [div_le_iff₀ hc] at hL
  refine (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ p^(3/2:ℝ))).trans_eq ?_
  rw [sparseRate]; ring

theorem cut_scale {x y z u c H : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hx : x ≤ H*y) (hz : z ≤ c/(2*H)*x) (hu : c*y-z ≤ u) : c/(2*H)*x ≤ u := by
  have he := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ c/(2*H))
  rw [show c/(2*H) * (H*y) = c*y/2 by field_simp] at he
  linarith only [he,hz,hu]

theorem cut_radius (k b : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ δ t : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (cutK k b:ℝ)*δ ≤ 1/2 ∧ 0 < t ∧
      t < δ^k/2 ∧ b*t < ε ∧
      ((b:ℝ)+1)*t ≤ 1/4 ∧ cutD k b*(((b:ℝ)+1)*t) ≤ 1/8 ∧
      (cutB k b:ℝ)*(((b:ℝ)+1)*t) ≤ 1/4 ∧ t ≤ (c/cutPowerPrice k b)^2 ∧
      t ≤ Real.exp (1-cutPowerPrice k b/c) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have low (a : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ t in 𝓝[>] (0:ℝ), a*t < r :=
    (ht.const_mul a).eventually (gt_mem_nhds (by simpa using hr : a*0 < r))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ',hd⟩ := (pos.and ((ht.eventually (gt_mem_nhds zero_lt_one)).and
    (low (cutK k b) (by norm_num : (0:ℝ) < 1/2)))).exists
  have hd' : 0 < δ := hδ
  have hP := cutPowerPrice_pos k b
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < δ^k/2 ∧ b*t < ε ∧
      ((b:ℝ)+1)*t ≤ 1/4 ∧ cutD k b*(((b:ℝ)+1)*t) ≤ 1/8 ∧
      (cutB k b:ℝ)*(((b:ℝ)+1)*t) ≤ 1/4 ∧ t ≤ (c/cutPowerPrice k b)^2 ∧
      t ≤ Real.exp (1-cutPowerPrice k b/c) := by
    filter_upwards [pos,ht.eventually (gt_mem_nhds (by positivity : 0 < δ^k/2)),
      low b hε,low ((b:ℝ)+1) (by norm_num : (0:ℝ) < 1/4),
      low (cutD k b*((b:ℝ)+1)) (by norm_num : (0:ℝ) < 1/8),
      low ((cutB k b:ℝ)*((b:ℝ)+1)) (by norm_num : (0:ℝ) < 1/4),
      ht.eventually (gt_mem_nhds (by positivity : 0 < (c/cutPowerPrice k b)^2)),
      ht.eventually (gt_mem_nhds (Real.exp_pos (1-cutPowerPrice k b/c)))]
      with t ht₀ ht₁ ht₂ ht₃ ht₄ ht₅ ht₆ ht₇
    rw [mul_assoc] at ht₄ ht₅
    exact ⟨ht₀,ht₁,ht₂,ht₃.le,ht₄.le,ht₅.le,le_of_lt ht₆,le_of_lt ht₇⟩
  obtain ⟨t,h⟩ := hs.exists
  exact ⟨δ,t,hd',le_of_lt hδ',hd.le,h⟩

/-- Theorem 6.1. Both sparse estimates with constants depending only
on the maximum arity and incidence of the constraints. -/
theorem sparse_bounds : SparseBounds := by
  intro k b _ _
  obtain ⟨ε,c,hε,hc,hs⟩ := sectors_uniform (cutK k b) (cutDepthPrice_nn k b)
  have hH := cutH_pos k b
  let a := c/(2*cutH k b)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,t,hδ,hδ',ht,ht₀,ht₁,ht₂,ht₃,ht₄,ht₅,ht₆,ht₇⟩ := cut_radius k b hε ha
  refine ⟨t,a,ht₀,ha,?_⟩
  intro n m hn F h hp
  have hd : Degree h.events (cutK k b) (cutB k b) := h.degree
  have hr := hd.regime (by positivity : 0 ≤ ((b:ℝ)+1)*t) ht₃ ht₄ ht₅ (h.events_small ht₀.le hp)
  have hz := h.total_charges hδ hδ' ht (fun e => (hp e).trans_lt ht₁)
  obtain ⟨hu,hv⟩ := h.bounds (by omega) ht₀.le ht₂ hc hp hs hz hr
  have hh (e) := rate_absorb (cutPowerPrice_pos k b) ha (F.fraction_nn e)
    ((hp e).trans ht₆) ((hp e).trans ht₇)
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun e _ => (hh e).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun e _ => (hh e).2
  simp only [← Finset.mul_sum] at h₁ h₂
  exact ⟨cut_scale hc hH hz.mass h₁ hu,cut_scale hc hH hz.rate h₂ hv⟩


/-- Every proper intersection has a constraint with positive loss. -/
theorem Cuts.sparse.some_positive {n m : ℕ} {F : Cuts n m} (h : F.sparse k b)
    (hne : F.body ≠ cube n) : ∃ e, 0 < F.fraction e := by
  by_contra! hh
  apply hne
  refine Subset.antisymm (fun _ hx => hx.1) (fun x hx => ⟨hx,fun e => ?_⟩)
  have he : F.region e = cube (F.size e) := by
    by_contra hn
    have ht := loss_pos (h.1 e).2.2.1 (h.1 e).2.2.2.1 hn
    rw [h.loss_region] at ht
    exact ht.not_ge (hh e)
  rw [he]
  exact project_cube (F.idx e) hx

/-- The strict inequalities following Theorem 6.1, for every proper
intersection under the same smallness condition. -/
theorem sparse_strict (k b : ℕ) (hk : 0 < k) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n m : ℕ, 2 ≤ n → ∀ F : Cuts n m, F.sparse k b →
      (∀ e, F.fraction e ≤ ε) → F.body ≠ cube n → 0 < G F.body ∧ 0 < deficit F.body := by
  obtain ⟨ε,c,hε,hc,h⟩ := sparse_bounds k b hk hb
  refine ⟨ε,hε,?_⟩
  intro n m hn F hs hp hne
  obtain ⟨e,he⟩ := hs.some_positive hne
  obtain ⟨hg,hd⟩ := h n m hn F hs hp
  have h₁ : 0 < ∑ j, F.fraction j :=
    he.trans_le (Finset.single_le_sum (fun j _ => F.fraction_nn j) (Finset.mem_univ e))
  have h₂ : 0 < sparseRate (F.fraction e) :=
    mul_pos (Real.rpow_pos_of_pos he _) (zero_lt_one.trans_le (L_pos he (F.fraction_le e)))
  have h₃ : 0 < ∑ j, sparseRate (F.fraction j) :=
    h₂.trans_le (Finset.single_le_sum (fun j _ => rate_nn (F.fraction_nn j)
      (F.fraction_le j)) (Finset.mem_univ e))
  exact ⟨(mul_pos hc h₁).trans_le hg,(mul_pos hc h₃).trans_le hd⟩


end Midpoint
