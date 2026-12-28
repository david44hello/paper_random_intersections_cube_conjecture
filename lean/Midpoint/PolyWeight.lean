-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BaseLoss

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem product_small {t f b N : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hf : 0 ≤ f) (hf' : f ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1) (hn : 1 ≤ N) :
    D t * (b * f) ≤ 4*N*(3/10*b*f*D f) + D t * t / (4*N) := by
  have hn' : 0 < N := by linarith
  have hd := D_nonneg ht.le ht'
  rcases hf.eq_or_lt with h | h
  · subst f
    simp only [mul_zero,zero_mul,zero_add]
    positivity
  have hl : L t ≤ L f := by
    rw [L,L,ite_eq_right ht.ne',ite_eq_right h.ne']
    exact Real.log_le_log (by positivity) (by gcongr)
  have hl' := L_pos ht ht'
  have h₁ : b*t*f ≤ N*b*f^2+t^2/(4*N) := by
    apply sub_le_iff_le_add'.mp
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hb (sq_nonneg (t-2*N*f)),
      mul_le_of_le_one_left (sq_nonneg t) hb']
  have h₂ : b*t*f*L t ≤ N*b*f^2*L f + t^2/(4*N)*L t := by
    refine (mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ L t)).trans ?_
    rw [add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _
  have h₃ : 0 ≤ N*b*f^2*L f := by
    have : 0 ≤ L f := by linarith
    positivity
  rw [D_eq,D_eq,show t*L t*t/(4*N) = t^2/(4*N)*L t by ring]
  linarith

theorem graph_bound (hK : Inside K) (i : Fin n) {x : Space n}
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    D t * (B K i x * (1-B K i x)) ≤
      4*n*lineCost K i x + D t * missBase K i t x +
        (layer n t).indicator (fun _ => D t * t / (4*n)) x := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from Fin.pos i)
  have hc := cost_coercive hK i x
  have hc₀ := cost_nonnegative hK i x
  have hm := (missBase_bounds hK i t x).1
  have hd := D_nonneg ht.le ht'
  obtain ⟨h₀,h₁⟩ := hK.range i x
  have h₂ := sub_nonneg.mpr h₁
  have h₃ := sub_le_self 1 h₀
  have h₄ : 0 ≤ (layer n t).indicator (fun _ => D t * t / (4*n)) x :=
    indicator_nonneg (fun _ _ => by positivity) _
  by_cases h : t ≤ 1-B K i x
  · have hh := mul_le_mul_of_nonneg_left (D_mono ht.le h h₃) (mul_nonneg h₀ h₂)
    linarith [mul_nonneg hd hm,le_mul_of_one_le_left hc₀ hn]
  by_cases hz : x ∈ layer n t
  · rw [indicator_of_mem hz]
    linarith [product_small ht ht' h₂ (le_of_not_ge h) h₀ h₁ hn,
      mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 4*n by positivity),mul_nonneg hd hm]
  have he : x ∈ base i t := by
    intro j _
    have h' := face_le x j
    have hf : t ≤ faceDistance x := le_of_not_gt hz
    unfold distCoord at h'
    linarith
  have hb : 0 < B K i x := by linarith
  rw [missBase,indicator_of_mem (show x ∈ base i t ∩ {z | 0 < B K i z} from ⟨he,hb⟩)]
  linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₂ h₁) hd,
    mul_nonneg (show (0:ℝ) ≤ 4*n by positivity) hc₀]

theorem integrated_graph (hK : Inside K) (hc : contacts K) (i : Fin n)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ht'' : D t ≤ 1/(n:ℝ)^2) :
    D t * (∫ x, B K i x * (1-B K i x) ∂Face.μ n) ≤
      4*n*(∫ x, lineCost K i x ∂Face.μ n) + 126 * M K + D t * t^2 / 4 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Fin.pos i
  have hd := D_nonneg ht.le ht'
  have hf : Integrable (fun x => B K i x * (1-B K i x)) (Face.μ n) :=
    (B_L2 hK i).integrable_mul ((memLp_const (1:ℝ)).sub (B_L2 hK i))
  have hg := (cost_int hK.body hK.sub hK.signs i (μ := Face.μ n)).const_mul (4*n:ℝ)
  have hi := (missBase_int hK i t).const_mul (D t)
  have hj := (integrable_const (μ := Face.μ n) (D t*t/(4*n))).indicator (layer_meas t)
  have h := integral_mono (hf.const_mul (D t)) ((hg.add hi).add hj)
    (fun _ => graph_bound hK i ht ht')
  rw [integral_const_mul,integral_add' (hg.add hi) hj, integral_add' hg hi,
    integral_const_mul,integral_const_mul,integral_indicator_const _ (layer_meas t),
    smul_eq_mul] at h
  have hm : (Face.μ n).real (layer n t) * (D t*t/(4*n)) ≤ D t*t^2/4 := by
    refine (mul_le_mul_of_nonneg_right (layer_mass ht.le ht') (by positivity)).trans_eq ?_
    field_simp
  linarith [base_control hK hc i ht.le ht' ht'']

theorem summed_graph (hK : Inside K) (hc : contacts K)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (ht'' : D t ≤ 1/(n:ℝ)^2)
    (hp : loss K ≤ 1/2) (he : n*t^2 = loss K) :
    D t * loss K ≤ 520*n*M K := by
  have hd := D_nonneg ht.le ht'
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => integrated_graph hK hc i ht ht' ht''
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← M_eq_cost hK.body hK.sub hK.signs,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
  have hl := loss_nonneg hK.sub
  linarith [mul_le_mul_of_nonneg_left (resampling_loss hK) hd,
    mul_le_mul_of_nonneg_left hp (mul_nonneg hd hl),congrArg (fun x => D t*x) he]

theorem poly_scale {p N : ℝ} (hp : 0 < p) (hn : 1 ≤ N) :
    p^(3/2:ℝ) * L p ≤ 2 * Real.sqrt N * (D (Real.sqrt (p/N)) * p) := by
  have hn₀ : 0 < N := by linarith
  have hr := Real.sqrt_pos.mpr hn₀
  have hp' := Real.sqrt_pos.mpr hp
  have he : p^(3/2:ℝ) = Real.sqrt p * p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one hp.ne',show (1:ℝ)/2+1=3/2 by ring]
  have ht := Real.sqrt_pos.mpr (div_pos hp hn₀)
  have h₁ : L p ≤ 2 * L (Real.sqrt (p/N)) := by
    rw [L,L,ite_eq_right hp.ne',ite_eq_right ht.ne',
      Real.log_div (Real.exp_pos _).ne' hp.ne',Real.log_exp,
      Real.log_div (Real.exp_pos _).ne' ht.ne',Real.log_exp,
      Real.log_sqrt (div_nonneg hp.le hn₀.le),Real.log_div hp.ne' hn₀.ne']
    linarith [Real.log_nonneg hn]
  rw [he,D_eq]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [Real.sqrt_div hp.le]
  field_simp

theorem poly_M (hn : 2 ≤ n) (hK : Inside K) (hc : contacts K)
    (hp : 0 < loss K) (hp' : loss K ≤ 1/2)
    (ht : D (Real.sqrt (loss K/n)) ≤ 1/(n:ℝ)^2) :
    (1:ℝ)/1040 / (n:ℝ)^(3/2:ℝ) * loss K^(3/2:ℝ) * L (loss K) ≤ M K := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hh := summed_graph hK hc (Real.sqrt_pos.mpr (div_pos hp hn₀))
    (Real.sqrt_le_one.mpr ((div_le_self hp.le hn').trans (by linarith))) ht hp'
    (by rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hn₀.ne'])
  have h := (poly_scale hp hn').trans (mul_le_mul_of_nonneg_left hh (by positivity))
  have he : (n:ℝ)^(3/2:ℝ) = Real.sqrt n * n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add_one hn₀.ne',show (1:ℝ)/2+1=3/2 by ring]
  rw [he,div_mul_eq_mul_div (1/1040:ℝ),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end Midpoint
