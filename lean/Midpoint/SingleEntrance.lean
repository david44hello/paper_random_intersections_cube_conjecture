-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.SectionContraction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

def squeezeAxis (i : Fin n) (r : ℝ) (x : Space n) := Function.update x i (r*x i)

def enter (K : Set (Space n)) (i : Fin n) (r t : ℝ) :=
  {x : Space n | |x i| ≤ 1-t ∧ x ∉ K ∧ squeezeAxis i r x ∈ K}

theorem enter_meas (hK : Inside K) (i : Fin n) (r t : ℝ) :
    MeasurableSet (enter K i r t) := by
  unfold enter
  exact (measurableSet_le (measurable_pi_apply i).abs measurable_const).inter
    (hK.body.compact.measurableSet.compl.inter
      (hK.body.compact.measurableSet.preimage (by unfold squeezeAxis; fun_prop)))

theorem axis_contract (hK : Inside K) (i : Fin n) {x : Space n}
    (hx : x ∈ K) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : squeezeAxis i r x ∈ K := by
  have ht : x i ∈ lineSet K i x := by change Function.update x i (x i) ∈ K; simpa
  change r*x i ∈ lineSet K i x
  rcases (hK.shape i x).2 with h | h
  · simp [h.1] at ht
  rw [h] at ht ⊢
  apply abs_le.mp
  rw [abs_mul,abs_of_nonneg hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans (abs_le.mpr ht)

theorem enter_length (hK : Inside K) (i : Fin n) (x : Space n)
    {r t : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    retention (enter K i r t) i x =
      min (1-t) (B K i x/r) - min (1-t) (B K i x) := by
  have hr₀ : 0 < r := by linarith
  have ht₀ := sub_nonneg.mpr ht'
  have ht₁ := sub_le_self 1 ht
  obtain ⟨hb,h⟩ := hK.shape i x
  have he : lineSet (enter K i r t) i x =
      {u : ℝ | |u| ≤ 1-t ∧ u ∉ lineSet K i x ∧ r*u ∈ lineSet K i x} := by
    ext u
    simp [lineSet,enter,squeezeAxis]
  rw [retention,he]
  rcases h with ⟨h,h'⟩ | h
  · simp [h,h']
  rw [h]
  have hle : B K i x ≤ B K i x / r :=
    (le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right hb.1 hr')
  let b := min (1-t) (B K i x)
  let c := min (1-t) (B K i x / r)
  have hbc : b ≤ c := min_le_min le_rfl hle
  have hb₀ : b ∈ Icc (0:ℝ) 1 := ⟨le_min ht₀ hb.1,(min_le_left _ _).trans ht₁⟩
  have hc₀ : c ∈ Icc (0:ℝ) 1 := ⟨hb₀.1.trans hbc,(min_le_left _ _).trans ht₁⟩
  have heq : {u : ℝ | |u| ≤ 1-t ∧ u ∉ Icc (-B K i x) (B K i x) ∧
      r*u ∈ Icc (-B K i x) (B K i x)} = Icc (-c) c \ Icc (-b) b := by
    ext u
    simp only [mem_ofPred_eq,Set.mem_sdiff,mem_Icc,← abs_le,abs_mul,abs_of_pos hr₀]
    simp only [b,c,le_min_iff,le_div_iff₀ hr₀,mul_comm r]
    tauto
  rw [heq,measureReal_sdiff (Icc_subset_Icc (neg_le_neg hbc) hbc) measurableSet_Icc,
    mass_radius hc₀,mass_radius hb₀]

theorem enter_bound (hK : Inside K) (i : Fin n) (x : Space n)
    {r t : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D t * retention (enter K i r t) i x ≤ 7 * lineCost K i x ∧
    t^2 * retention (enter K i r t) i x ≤ 7 * (1-r) * lineCost K i x := by
  have h₀ := cost_nonnegative hK i x
  have h₁ := cost_coercive hK i x
  have hd := D_nonneg ht ht'
  obtain ⟨hb,hb'⟩ := hK.range i x
  rw [enter_length hK i x hr hr' ht ht']
  by_cases h : 1-t ≤ B K i x
  · have hle : B K i x ≤ B K i x / r :=
      (le_div_iff₀ (by linarith : 0 < r)).mpr (mul_le_of_le_one_right hb hr')
    rw [min_eq_left h,min_eq_left (h.trans hle),sub_self,mul_zero,mul_zero]
    have := sub_nonneg.mpr hr'
    constructor <;> positivity
  have htB : t ≤ 1-B K i x := by linarith
  have h₂ := D_mono ht htB (sub_le_self _ hb)
  have h₃ := length_difference hb hb' (sub_le_self 1 ht) hr hr'
  obtain ⟨ha,hb₂⟩ := le_min_iff.mp h₃
  have h₄ : t ≤ D t := by
    rw [D]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos ht ht')]
  have h₅ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb (sub_nonneg.mpr hb'))
  constructor
  · linarith [mul_le_mul_of_nonneg_left hb₂ hd]
  · have hl : t^2 ≤ (1-B K i x)*D (1-B K i x) := by
      rw [sq]; exact mul_le_mul htB (h₄.trans h₂) ht (sub_nonneg.mpr hb')
    have hm := mul_le_mul_of_nonneg_left hl hb
    have hq : 2*B K i x*t^2 ≤ 7*lineCost K i x := by linarith
    linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg t),
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hr')]

theorem enter_mass (hK : Inside K) (i : Fin n) {r t : ℝ}
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D t * (Face.μ n).real (enter K i r t) ≤ 7 * ∫ x, lineCost K i x ∂Face.μ n ∧
    t^2 * (Face.μ n).real (enter K i r t) ≤ 7 * (1-r) * ∫ x, lineCost K i x ∂Face.μ n := by
  have he := average_line (enter_meas hK i r t) i (f := fun _ => (1:ℝ))
    measurable_const (integrable_const _) (fun _ _ => rfl)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  have hi : Integrable (retention (enter K i r t) i) (Face.μ n) := by
    refine bound_int (retention_meas (enter_meas hK _ _ _) i) (C := 1) ?_
    intro x
    obtain ⟨h,h'⟩ := retention_range (enter K i r t) i x
    rwa [abs_of_nonneg h]
  have hj : Integrable (lineCost K i) (Face.μ n) := cost_int hK.body hK.sub hK.signs i
  rw [he,← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hi.const_mul _) (hj.const_mul _) fun x => (enter_bound hK i x hr hr' ht ht').1,
    integral_mono (hi.const_mul _) (hj.const_mul _) fun x => (enter_bound hK i x hr hr' ht ht').2⟩

end Midpoint
