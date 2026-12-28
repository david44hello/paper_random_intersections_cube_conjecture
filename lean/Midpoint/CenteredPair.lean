-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.EntropyTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {A : Set (Space n)}

def centeredEvent (A : Set (Space n)) (x : Space n) :=
  A.indicator (fun _ => (1:ℝ)) x - (Face.μ n).real A

theorem centered_meas (hA : MeasurableSet A) : Measurable (centeredEvent A) :=
  (measurable_const.indicator hA).sub measurable_const

theorem centered_bound (A : Set (Space n)) (x : Space n) : |centeredEvent A x| ≤ 1 := by
  have h : (Face.μ n).real A ≤ 1 := measureReal_le_one
  have h' : 0 ≤ (Face.μ n).real A := measureReal_nonneg
  rw [centeredEvent,indicator,abs_le]
  split <;> constructor <;> linarith

theorem centered_int (hA : MeasurableSet A) : Integrable (centeredEvent A) (Face.μ n) :=
  bound_int (centered_meas hA) (centered_bound A)

theorem centered_zero (hA : MeasurableSet A) : (∫ x, centeredEvent A x ∂Face.μ n) = 0 := by
  unfold centeredEvent
  rw [integral_sub ((integrable_const _).indicator hA) (integrable_const _),
    integral_indicator_const _ hA,integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one,
    sub_self]

theorem coordinate_bound (hA : MeasurableSet A) (i : Fin n) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hb : ∀ u, |g u| ≤ C) :
    |∫ x, centeredEvent A x * g (x i) ∂Face.μ n| ≤ biasMass A i * C := by
  have hi : Integrable g Face.marginal := bound_int hg hb
  have hg' : Integrable (fun x : Space n => g (x i)) (Face.μ n) :=
    bound_int (hg.comp (measurable_pi_apply i)) fun x => hb (x i)
  have hh : Integrable (fun u => marginalChance A i u * g u) Face.marginal :=
    hi.bdd_mul (chance_meas hA i).aestronglyMeasurable (c := 1)
      (ae_of_all _ fun _ => (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one)
  have he (x : Space n) : centeredEvent A x * g (x i) =
      A.indicator (fun y => g (y i)) x - (Face.μ n).real A * g (x i) := by
    by_cases h : x ∈ A <;> simp [centeredEvent,h]
    ring
  simp_rw [he]
  rw [integral_sub (hg'.indicator hA) (hg'.const_mul _),integral_indicator hA,
    integral_const_mul,eval_integral i hg,eval_on_set hA i hg hi,← integral_const_mul,
    ← integral_sub hh (hi.const_mul _),biasMass,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((bias_int hA i).abs.mul_const _)
  filter_upwards with u
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg _)

theorem two_coordinate_bound (hA : MeasurableSet A) (i : Fin n) {F : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ u v, |F u v| ≤ 2) :
    |∫ z, centeredEvent A z.1 * centeredEvent A z.2 * F (z.1 i) (z.2 i)
       ∂(Face.μ n).prod (Face.μ n)| ≤ 2 * biasMass A i ^ 2 := by
  let μ := Face.μ n
  let g := fun u => ∫ y, centeredEvent A y * F u (y i) ∂μ
  have hg : Measurable g := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × Space n => centeredEvent A p.2 * F p.1 (p.2 i))
    apply Measurable.stronglyMeasurable
    exact ((centered_meas hA).comp measurable_snd).mul
      (hm.comp (show Measurable (fun p : ℝ × Space n => (p.1,p.2 i)) by fun_prop))
  have hg' (u : ℝ) : |g u| ≤ biasMass A i * 2 :=
    coordinate_bound hA i (g := F u) (hm.comp measurable_prodMk_left) (hb u)
  let f := fun z : Space n × Space n => centeredEvent A z.1 * centeredEvent A z.2 * F (z.1 i) (z.2 i)
  have hf : Measurable f :=
    (((centered_meas hA).comp measurable_fst).mul ((centered_meas hA).comp measurable_snd)).mul
      (hm.comp (show Measurable (fun p : Space n × Space n => (p.1 i,p.2 i)) by fun_prop))
  have hi : Integrable f (μ.prod μ) := by
    refine bound_int hf (C := 2) ?_
    intro z
    unfold f
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (centered_bound A _)).trans (centered_bound A _))).trans
        (hb _ _)
  change |∫ z, f z ∂μ.prod μ| ≤ _
  rw [integral_prod _ hi]
  have he (x : Space n) : (∫ y, f (x,y) ∂μ) = centeredEvent A x * g (x i) := by
    unfold f g
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp_rw [he]
  exact (coordinate_bound hA i hg hg').trans_eq (by ring)

def scoreTerm (x y : ℝ) := min 2 (3*(ratio x y)^2-1)

theorem scoreTerm_meas : Measurable (Function.uncurry scoreTerm) := by
  unfold Function.uncurry scoreTerm ratio
  fun_prop

theorem scoreTerm_abs (x y : ℝ) : |scoreTerm x y| ≤ 2 := by
  rw [scoreTerm,abs_le]
  exact ⟨le_min (by norm_num) (by nlinarith [sq_nonneg (ratio x y)]),min_le_left _ _⟩

theorem pairScore_sum {x y : Space n} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    pairScore (x,y) = ∑ i, scoreTerm (x i) (y i) - 2 := by
  have h (i : Fin n) : scoreTerm (x i) (y i) = 3*(ratio (x i) (y i))^2-1 := by
    unfold scoreTerm
    apply min_eq_right
    have h₀ := pow_le_pow_left₀ (abs_nonneg _)
      (ratio_le (cube_mem.mp hx i) (cube_mem.mp hy i)) 2
    rw [sq_abs] at h₀
    linarith
  simp_rw [h]
  simp [pairScore,score,normalDiff,sqNorm,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

def centeredScore (A : Set (Space n)) (z : Space n × Space n) :=
  centeredEvent A z.1 * centeredEvent A z.2 * pairScore z

theorem centeredScore_int (hA : MeasurableSet A) :
    Integrable (centeredScore A) ((Face.μ n).prod (Face.μ n)) := by
  refine pairScore_int.bdd_mul (c := 1) (((centered_meas hA).comp measurable_fst).mul
    ((centered_meas hA).comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖centeredEvent A p.1 * centeredEvent A p.2‖ ≤ 1
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (centered_bound A _)).trans (centered_bound A _)

theorem centeredScore_bound (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A) :
    |∫ z, centeredScore A z ∂(Face.μ n).prod (Face.μ n)| ≤
      32 * ((Face.μ n).real A)^2 * Real.log (1/(Face.μ n).real A) := by
  let m := (Face.μ n).prod (Face.μ n)
  let g := fun z : Space n × Space n => centeredEvent A z.1 * centeredEvent A z.2
  let f := fun (i : Fin n) (z : Space n × Space n) => g z * scoreTerm (z.1 i) (z.2 i)
  have hg : Integrable g m := (centered_int hA).mul_prod (centered_int hA)
  have hi (i : Fin n) : Integrable (f i) m := by
    have h := scoreTerm_meas.comp
      (show Measurable (fun z : Space n × Space n => (z.1 i,z.2 i)) by fun_prop)
    exact hg.mul_bdd (c := 2) h.aestronglyMeasurable (ae_of_all _ fun _ => scoreTerm_abs _ _)
  have he : centeredScore A =ᵐ[m] fun z => (∑ i, f i z) - g z*2 := by
    filter_upwards [cube_pair_ae] with z hz
    have hh : pairScore z = (∑ i, scoreTerm (z.1 i) (z.2 i)) - 2 := pairScore_sum hz.1 hz.2
    simp only [centeredScore,f,g,hh,mul_sub,Finset.mul_sum]
  have h₀ : (∫ z, g z ∂m) = 0 := by
    unfold g m
    rw [integral_prod_mul,centered_zero hA,zero_mul]
  rw [integral_congr_ae he,integral_sub (integrable_finsetSum _ (fun i _ => hi i)) (hg.mul_const _),
    integral_mul_const,h₀,zero_mul,sub_zero,integral_finsetSum _ (fun i _ => hi i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    two_coordinate_bound hA i scoreTerm_meas scoreTerm_abs
  rw [← Finset.mul_sum] at hh
  exact hh.trans (by linarith [total_bias hA hp])

end Midpoint
