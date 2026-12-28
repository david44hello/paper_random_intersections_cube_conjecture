-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.CornerLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ}

theorem log_mul_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ x * Real.log (y/x) ∧ x * Real.log (y/x) ≤ y-x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [hxy]
  have h₁ := (one_le_div h).mpr hxy
  have h₂ := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one h₁)
  refine ⟨mul_nonneg h.le (Real.log_nonneg h₁), (mul_le_mul_of_nonneg_left h₂ h.le).trans_eq ?_⟩
  field_simp

theorem W_endpoint {u a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ a) :
    |W (1-u) - 6*u*Real.log (1/a)| ≤ 18*a := by
  have h₁ := log_mul_upper hu (show u ≤ 2*a by linarith)
  have h₂ := log_mul_upper (show 0 ≤ 2-u by linarith) (show 2-u ≤ 2 by linarith)
  have he : u*Real.log (2/u) = u*Real.log (1/a) + u*Real.log (2*a/u) := by
    rcases hu.eq_or_lt with rfl | h
    · simp
    rw [← mul_add,← Real.log_mul (by positivity) (by positivity)]
    congr 2
    field_simp
  rw [W,sub_sub_cancel,show 1+(1-u) = 2-u by ring,he]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith [mul_le_of_le_one_right hu (hu'.trans ha')]⟩

theorem W_slope {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    W y - W x ≤ 18 * (y-x) := by
  have h₁ : 18*x - W x ≤ 18*y - W y := by
    apply compare_ends h ((continuous_const.mul continuous_id).sub weight_continuous).continuousOn
    intro t ht
    have ht₀ := hx.trans_lt ht.1
    have ht₁ := ht.2.trans_le hy
    refine ⟨_,((hasDerivAt_id' t).const_mul 18).sub
      (weight_derivative (by linarith) ht₁),?_⟩
    linarith [log_ratio_ge ht₀.le ht₁]
  linarith

theorem hole_edges {i j : Fin n} {a : ℝ} (ha : a ≤ 1/2) {x : Space n}
    (hx : x ∈ hole i j a) :
    1-|x i| ∈ Icc (0:ℝ) a ∧ 1-|x j| ∈ Icc (0:ℝ) a ∧
      (1-|x i|)+(1-|x j|) = 2-|x i+x j| := by
  have h : 2-a < |x i+x j| := lt_of_not_ge fun h => hx.2 ⟨hx.1,h⟩
  have hi := cube_mem.mp hx.1 i
  have hj := cube_mem.mp hx.1 j
  have hh := abs_add_le (x i) (x j)
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  rcases lt_or_ge (x i+x j) 0 with h₀ | h₀
  · rw [abs_of_neg h₀] at h ⊢
    rw [abs_of_nonpos (by linarith [(abs_le.mp hj).1] : x i ≤ 0),
      abs_of_nonpos (by linarith [(abs_le.mp hi).1] : x j ≤ 0)]
    ring
  rw [abs_of_nonneg h₀] at h ⊢
  rw [abs_of_nonneg (by linarith [(abs_le.mp hj).2] : 0 ≤ x i),
    abs_of_nonneg (by linarith [(abs_le.mp hi).2] : 0 ≤ x j)]
  ring

theorem hole_ignored (i j k : Fin n) (hi : i ≠ k) (hj : j ≠ k) (a : ℝ)
    {f : ℝ → ℝ} (hc : Continuous f) (hm : (∫ t, f t ∂Face.marginal) = 0) :
    (∫ x in hole i j a, f (x k) ∂Face.μ n) = 0 := by
  have hg : Continuous (fun x : Space n => f (x k)) := hc.comp (continuous_apply k)
  have hh := hole_meas i j a
  rw [← integral_indicator hh,Face.μ,← refresh_integral k (hg.measurable.indicator hh)
    ((Face.int hg).indicator hh)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Face.ae_cube n] with x hx
  have he : (fun t => (hole i j a).indicator (fun y => f (y k)) (Function.update x k t))
      =ᵐ[Face.marginal] fun t => if 2-a < |x i+x j| then f t else 0 := by
    filter_upwards [marginal_ae] with t ht
    have hcube : Function.update x k t ∈ cube n := by
      apply cube_mem.mpr
      intro l
      by_cases h : l = k
      · simpa [h] using (show |t| ≤ 1 from abs_le.mpr ht)
      simpa [h] using cube_mem.mp hx l
    simp [indicator,hole,cut,hcube,hi,hj]
  rw [integral_congr_ae he]
  by_cases h : 2-a < |x i+x j| <;> simp [h,hm]

theorem sum_hole (i j : Fin n) (hij : i ≠ j) (a : ℝ)
    {f : ℝ → ℝ} (hc : Continuous f) (hm : (∫ t, f t ∂Face.marginal) = 0) :
    (∫ x in hole i j a, ∑ k, f (x k) ∂Face.μ n) =
      ∫ x in hole i j a, f (x i) + f (x j) ∂Face.μ n := by
  have hi (k : Fin n) : IntegrableOn (fun x => f (x k)) (hole i j a) (Face.μ n) :=
    (Face.int (hc.comp (continuous_apply k))).integrableOn
  rw [integral_finsetSum _ (fun k _ => hi k),integral_add (hi i) (hi j)]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin n))) ?_,Finset.sum_pair hij]
  intro k _ hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  exact hole_ignored i j k (Ne.symm hk.1) (Ne.symm hk.2) a hc hm

theorem weight_sum_hole (i j : Fin n) (hij : i ≠ j) (a : ℝ) :
    M (cut i j a) = ∫ x in hole i j a, W (x i)+W (x j) ∂Face.μ n := by
  rw [M,uniform_cube_eq]
  apply sum_hole i j hij a weight_continuous
  rw [Face.marginal,integral_smul_measure,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),weight_mean_zero,smul_zero]

theorem W_edge_error {x a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hx : 1-|x| ∈ Icc (0:ℝ) a) :
    |W x - 6*(1-|x|)*Real.log (1/a)| ≤ 18*a := by
  have h := W_endpoint ha (by linarith) hx.1 hx.2
  rw [sub_sub_cancel] at h
  have he : W |x| = W x := by
    rcases le_total x 0 with h | h
    · rw [abs_of_nonpos h,weight_even]
    rw [abs_of_nonneg h]
  rwa [he] at h

theorem M_cut (i j : Fin n) (hij : i ≠ j) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    |M (cut i j a) - a^3 * Real.log (1/a)| ≤ 9*a^3 := by
  have hμ : (Face.μ n).real (hole i j a) = a^2/4 :=
    (mass_hole (cut_body i j ha') (cut_sub i j a)).trans (cut_loss _ _ hij ha.le ha')
  have hd := hole_depth i j hij ha.le ha'
  have hf : Integrable (fun x : Space n => W (x i) + W (x j)) (Face.μ n) :=
    Face.int ((weight_continuous.comp (continuous_apply i)).add (weight_continuous.comp (continuous_apply j)))
  have hg : Integrable (fun x : Space n => 6*Real.log (1/a)*(2-|x i+x j|)) (Face.μ n) :=
    Face.int (by fun_prop)
  rw [weight_sum_hole i j hij,show a^3 * Real.log (1/a) =
    6*Real.log (1/a)*(a^3/6) by ring,← hd,← integral_const_mul,
    ← integral_sub hf.integrableOn hg.integrableOn,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := 36*a) ?_) ?_
  · filter_upwards [ae_restrict_mem (hole_meas i j a)] with x hx
    obtain ⟨h₁,h₂,he⟩ := hole_edges ha' hx
    rw [Real.norm_eq_abs,← he]
    have h := abs_add_le (W (x i)-6*(1-|x i|)*Real.log (1/a))
      (W (x j)-6*(1-|x j|)*Real.log (1/a))
    refine le_trans ?_ (h.trans ((add_le_add (W_edge_error ha ha' h₁)
      (W_edge_error ha ha' h₂)).trans_eq (by ring)))
    exact le_of_eq (congrArg abs (by ring))
  · simp only [measureReal_restrict_apply_univ,hμ]
    exact le_of_eq (by ring)

end Midpoint
