-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PartMoments

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

/-- A centered primitive is an average against centered threshold functions. -/
def bridge (s t : ℝ) := 1 - max s t - (1-s)*(1-t)

def stepSeg (d : ℝ → ℝ) (x t : ℝ) := (Iic x).indicator d t
def prefixSeg (d : ℝ → ℝ) (x : ℝ) := ∫ t, stepSeg d x t ∂seg

variable {d : ℝ → ℝ}

theorem step_meas (hd : BddOne d) : Measurable (Function.uncurry (stepSeg d)) :=
  (hd.meas.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)

theorem step_bdd (hd : BddOne d) (x t) : |stepSeg d x t| ≤ 1 := by
  by_cases h : t ≤ x <;> simp [stepSeg,h,hd.bound]

theorem prefix_bdd (hd : BddOne d) : BddOne (prefixSeg d) := by
  refine ⟨(step_meas hd).stronglyMeasurable.integral_prod_right'.measurable,fun x => ?_⟩
  simpa [prefixSeg] using norm_integral_le_of_norm_le_const (μ := seg) (f := stepSeg d x)
    (C := 1) (ae_of_all _ fun t => by simpa using step_bdd hd x t)

theorem step_swap (hd : BddOne d) {f : ℝ → ℝ} (hf : BddOne f) :
    (∫ x, f x * prefixSeg d x ∂seg) = ∫ s, ∫ x, f x * stepSeg d x s ∂seg ∂seg := by
  have hi : Integrable (Function.uncurry (fun x s => f x * stepSeg d x s)) (seg.prod seg) := by
    refine bound_int ((hf.meas.comp measurable_fst).mul (step_meas hd)) (C := 1) ?_
    intro p
    change |f p.1 * stepSeg d p.1 p.2| ≤ 1
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf.bound _)).trans (step_bdd hd _ _)
  rw [← integral_integral_swap hi]
  simp_rw [integral_const_mul]
  rfl

theorem step_cov (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (d : ℝ → ℝ) :
    (∫ x, stepSeg d x s * stepSeg d x t ∂seg) = (1-max s t)*(d s*d t) := by
  have h : (fun x => stepSeg d x s * stepSeg d x t) =
      (Ici (max s t)).indicator (fun _ => d s*d t) := by
    ext x
    simp [stepSeg,indicator,max_le_iff]
    split_ifs <;> simp_all
  have hm : max s t ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans (le_max_left _ _),max_le hs.2 ht.2⟩
  rw [h, integral_indicator measurableSet_Ici,setIntegral_const,seg_measure hm,smul_eq_mul]

theorem step_section (hd : BddOne d) (s : ℝ) : BddOne (fun x => stepSeg d x s) := by
  refine ⟨(step_meas hd).comp measurable_prodMk_right, fun x => step_bdd hd _ _⟩

theorem prefix_square (hd : BddOne d) :
    (∫ x, prefixSeg d x ^ 2 ∂seg) =
      ∫ s, ∫ t, (1-max s t) * (d s*d t) ∂seg ∂seg := by
  simp_rw [sq]
  rw [step_swap hd (prefix_bdd hd)]
  apply integral_congr_ae
  filter_upwards [seg_ae] with s hs
  simp_rw [mul_comm (prefixSeg d _)]
  rw [step_swap hd (step_section hd s)]
  exact integral_congr_ae (seg_ae.mono fun t ht => step_cov s t hs ht d)

theorem bridge_range {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ bridge s t ∧ bridge s t ≤ s := by
  unfold bridge
  rcases le_total s t with h | h
  · rw [max_eq_right h]
    constructor <;> nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr ht.2),mul_nonneg hs.1 ht.1]
  rw [max_eq_left h]
  constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hs.2),mul_nonneg hs.1 ht.1]

theorem seg_int_of_bound {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ 1) : Integrable f seg := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  filter_upwards [seg_ae] with t ht
  simpa only [Real.norm_eq_abs] using h t ht

theorem pair_int_of_bound {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, |f s t| ≤ 1) :
    Integrable (Function.uncurry f) (seg.prod seg) := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  have h₁ : MeasurePreserving Prod.fst (seg.prod seg) seg := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (seg.prod seg) seg := measurePreserving_snd
  filter_upwards [h₁.quasiMeasurePreserving.ae seg_ae, h₂.quasiMeasurePreserving.ae seg_ae]
    with p hs ht
  simpa only [Real.norm_eq_abs, Function.uncurry] using h p.1 hs p.2 ht

theorem double_int_diff {f g : ℝ → ℝ → ℝ}
    (hf : Integrable (Function.uncurry f) (seg.prod seg))
    (hg : Integrable (Function.uncurry g) (seg.prod seg)) :
    (∫ s, ∫ t, f s t - g s t ∂seg ∂seg) =
    (∫ s, ∫ t, f s t ∂seg ∂seg) - ∫ s, ∫ t, g s t ∂seg ∂seg := by
  rw [← integral_sub (f := fun s => ∫ t, f s t ∂seg) (g := fun s => ∫ t, g s t ∂seg)
    hf.integral_prod_left hg.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with s hfs hgs
  exact integral_sub hfs hgs

theorem step_variance (hd : BddOne d) :
    (∫ x, (primSeg d x - ∫ t, (1-t)*d t ∂seg)^2 ∂seg) =
    ∫ s, ∫ t, bridge s t * (d s*d t) ∂seg ∂seg := by
  have hm := hd.meas
  let m := ∫ t, (1-t)*d t ∂seg
  have he : primSeg d =ᵐ[seg] prefixSeg d := seg_ae.mono fun _ hx => primSeg_eq hx d
  have hmean : (∫ x, prefixSeg d x ∂seg) = m :=
    (integral_congr_ae he.symm).trans (primSeg_mean hm hd.bound)
  have ha : (∫ x, (primSeg d x - m)^2 ∂seg) = (∫ x, prefixSeg d x^2 ∂seg) - m^2 := by
    have hp := prefix_bdd hd
    have h : (fun x => (primSeg d x - m)^2) =ᵐ[seg]
        fun x => prefixSeg d x^2 - (2*m)*prefixSeg d x + m^2 := by
      filter_upwards [he] with x hx
      rw [hx]; ring
    rw [integral_congr_ae h, integral_add (f := fun x => prefixSeg d x^2 - (2*m)*prefixSeg d x)
      ((hp.pow 2).int.sub (hp.int.const_mul _)) (integrable_const _),
      integral_sub (hp.pow 2).int (hp.int.const_mul _), integral_const_mul, hmean,
      integral_const,probReal_univ,one_smul]
    ring
  let u := fun s t => (1-max s t)*(d s*d t)
  let v := fun s t => (1-s)*d s*((1-t)*d t)
  have hu : Integrable (Function.uncurry u) (seg.prod seg) := by
    apply pair_int_of_bound (by unfold Function.uncurry u; fun_prop)
    intro s hs t ht
    unfold u
    rw [abs_mul, abs_mul, abs_of_nonneg
      (sub_nonneg.mpr (max_le hs.2 ht.2))]
    exact (mul_le_of_le_one_left (by positivity)
      (sub_le_self _ (hs.1.trans (le_max_left _ _)))).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (hd.bound _)).trans (hd.bound _))
  have hi : Integrable (fun s => (1-s)*d s) seg := by
    refine seg_int_of_bound (by fun_prop) fun s hs => ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hs.1)).trans (hd.bound _)
  have hv : Integrable (Function.uncurry v) (seg.prod seg) := hi.mul_prod hi
  have hdiff (s t) : bridge s t * (d s*d t) = u s t - v s t := by unfold bridge u v; ring
  simp_rw [hdiff]
  rw [ha, prefix_square hd, double_int_diff hu hv]
  unfold v u m
  rw [sq]
  simp_rw [integral_const_mul, integral_mul_const]

theorem bridge_integral {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t, bridge s t * t ∂seg) = s*(1-s^2)/6 := by
  let F := fun t => bridge s t * t
  have hc : Continuous F := by unfold F bridge; fun_prop
  have h₁ : (∫ t in (0:ℝ)..s, F t) = (1-s)*s^3/3 := by
    have he : EqOn F (fun t => (1-s) * t^2) (uIcc 0 s) := by
      rw [uIcc_of_le hs.1]
      intro t ht
      unfold F bridge
      rw [max_eq_left ht.2]
      ring
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring
  have h₂ : (∫ t in s..1, F t) = s*((1-s^2)/2-(1-s^3)/3) := by
    have he : EqOn F (fun t => s*(t-t^2)) (uIcc s 1) := by
      rw [uIcc_of_le hs.2]
      intro t ht
      unfold F bridge
      rw [max_eq_right ht.1]
      ring
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t^2)
        (continuous_id.intervalIntegrable s 1) ((continuous_id.pow 2).intervalIntegrable s 1),
      integral_id,integral_pow]
    norm_num
  rw [seg,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s 1),h₁,h₂]
  ring

def bridgeTerm (d : ℝ → ℝ) (s t : ℝ) := bridge s t * t * (d s ^ 2 / s)

theorem bridge_compare (d : ℝ → ℝ) {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    bridge s t * (d s*d t) ≤ (bridgeTerm d s t + bridgeTerm d t s)/2 := by
  have h := (bridge_range (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)).1
  have h₁ := hs.1
  have h₂ := ht.1
  have he : bridge t s = bridge s t := by unfold bridge; rw [max_comm,mul_comm]
  unfold bridgeTerm
  rw [he]
  field_simp
  nlinarith only [mul_nonneg h (sq_nonneg (t*d s-s*d t))]

theorem bridgeTerm_int (hd : BddOne d) :
    Integrable (Function.uncurry (bridgeTerm d)) (seg.prod seg) := by
  have hm := hd.meas
  apply pair_int_of_bound (by unfold Function.uncurry bridgeTerm bridge; fun_prop)
  intro s hs t ht
  obtain ⟨h,h'⟩ := bridge_range hs ht
  rcases hs.1.eq_or_lt with hz|hp
  · simp [bridgeTerm,← hz]
  rw [bridgeTerm,abs_of_nonneg (mul_nonneg (mul_nonneg h ht.1)
    (div_nonneg (sq_nonneg _) hs.1)),← mul_div_assoc,div_le_iff₀ hp,one_mul]
  have hd' : d s^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hd.bound s) 2
  exact (mul_le_of_le_one_right (mul_nonneg h ht.1) hd').trans
    ((mul_le_of_le_one_right h ht.2).trans h')

theorem bridgeTerm_integral (d : ℝ → ℝ) :
    (∫ s, ∫ t, bridgeTerm d s t ∂seg ∂seg) = (∫ t, (1-t^2)*d t^2 ∂seg)/6 := by
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [seg_ae_open] with s hs
  unfold bridgeTerm
  rw [integral_mul_const,bridge_integral (Ioo_subset_Icc_self hs)]
  have hp := hs.1
  field_simp

theorem even_gap (hd : Measurable d) (hb : ∀ t, |d t| ≤ 1) :
    (∫ x, (primSeg d x - ∫ t, (1-t)*d t ∂seg)^2 ∂seg) ≤
      (∫ t, (1-t^2)*d t^2 ∂seg) / 6 := by
  have h : BddOne d := ⟨hd,hb⟩
  let K := fun s t => bridge s t * (d s*d t)
  let J := Function.uncurry (bridgeTerm d)
  have hi : Integrable (Function.uncurry K) (seg.prod seg) := by
    apply pair_int_of_bound (by unfold Function.uncurry K bridge; fun_prop)
    intro s hs t ht
    obtain ⟨h₀,h₁⟩ := bridge_range hs ht
    unfold K
    rw [abs_mul, abs_mul,abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (by positivity) (h₁.trans hs.2)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hb _))
  have hJ : Integrable J (seg.prod seg) := bridgeTerm_int h
  have hs : MeasurePreserving Prod.fst (seg.prod seg) seg := measurePreserving_fst
  have ht : MeasurePreserving Prod.snd (seg.prod seg) seg := measurePreserving_snd
  have hj : Integrable (fun p => J (Prod.swap p)) (seg.prod seg) := hJ.swap
  have hle : (∫ p, Function.uncurry K p ∂seg.prod seg) ≤
      ∫ p, (J p + J (Prod.swap p))/2 ∂seg.prod seg := by
    apply integral_mono_ae hi ((hJ.add hj).div_const _)
    filter_upwards [hs.quasiMeasurePreserving.ae seg_ae_open,
      ht.quasiMeasurePreserving.ae seg_ae_open] with p hp hq
    exact bridge_compare d hp hq
  have he : (∫ p, J (Prod.swap p) ∂seg.prod seg) = ∫ p, J p ∂seg.prod seg :=
    integral_prod_swap J
  have he' : (∫ p, J p ∂seg.prod seg) = (∫ t, (1-t^2)*d t^2 ∂seg)/6 :=
    (integral_prod _ hJ).trans (bridgeTerm_integral d)
  rw [integral_div,integral_add hJ hj,he,he',add_self_div_two,integral_prod _ hi] at hle
  rw [step_variance h]
  exact hle

end Midpoint
