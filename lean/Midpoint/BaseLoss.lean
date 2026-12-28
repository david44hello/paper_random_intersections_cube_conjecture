-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.PartialScale
public import Midpoint.BoundaryMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem shrink_measure (J : Finset (Fin n)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hb : 1/2 ≤ r^n) :
    (Face.μ n).map (shrink J r) ≤ (2:ℝ≥0∞) • (Face.μ n) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply (shrink_cont J r).measurable hS,smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  exact shrink_mass J hr hr' hb hS

theorem contract_integral {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hb : 1/2 ≤ r^n)
    {f : Space n → ℝ} (hm : Measurable f) (hi : Integrable f (Face.μ n)) (hp : ∀ x, 0 ≤ f x) :
    (∫ x, f (r • x) ∂Face.μ n) ≤ 2 * ∫ x, f x ∂Face.μ n := by
  have he : (fun x : Space n => r • x) = shrink Finset.univ r := by ext; simp [shrink]
  have h := integral_mono_measure (shrink_measure Finset.univ hr hr' hb)
    (ae_of_all _ hp) (hi.smul_measure (by finiteness))
  rw [integral_map (shrink_cont _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofNat,smul_eq_mul,← he] at h
  exact h

def base (i : Fin n) (t : ℝ) : Set (Space n) :=
  {x | ∀ j, j ≠ i → |x j| ≤ 1-t}

theorem base_meas (i : Fin n) (t : ℝ) : MeasurableSet (base i t) := by
  have h : base i t = ⋂ j, ⋂ _ : j ≠ i, {x : Space n | |x j| ≤ 1-t} := by ext; simp [base]
  rw [h]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _).abs measurable_const

def missBase (K : Set (Space n)) (i : Fin n) (t : ℝ) (x : Space n) : ℝ :=
  (base i t ∩ {z | 0 < B K i z}).indicator (fun z => 1-B K i z) x

theorem missBase_bounds (hK : Inside K) (i : Fin n) (t : ℝ) (x : Space n) :
    missBase K i t x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hb,hb'⟩ := hK.range i x
  by_cases hx : x ∈ base i t ∩ {z | 0 < B K i z}
  · rw [missBase,indicator_of_mem hx]
    exact ⟨by linarith,by linarith⟩
  simp [missBase,hx]

theorem missBase_meas (hK : Inside K) (i : Fin n) (t : ℝ) :
    Measurable (missBase K i t) :=
  (measurable_const.sub (B_meas hK.body i)).indicator
    ((base_meas i t).inter (measurableSet_lt measurable_const (B_meas hK.body i)))

theorem missBase_int (hK : Inside K) (i : Fin n) (t : ℝ) :
    Integrable (missBase K i t) (Face.μ n) := by
  refine bound_int (missBase_meas hK i t) (C := 1) fun x => ?_
  have h := missBase_bounds hK i t x
  rw [abs_of_nonneg h.1]; exact h.2

def others (i : Fin n) := Finset.univ.erase i

theorem gainSet_meas (hK : Inside K) (i : Fin n) (r t : ℝ) :
    MeasurableSet (gainSet K (others i) r t) := by
  have he : gainSet K (others i) r t =
      base i t ∩ (Kᶜ ∩ (shrink (others i) r ⁻¹' K)) := by
    ext x
    simp [gainSet,others,base]
  rw [he]
  exact (base_meas i t).inter (hK.body.compact.measurableSet.compl.inter
    (hK.body.compact.measurableSet.preimage (shrink_cont _ _).measurable))

theorem gain_B (hK : Inside K) (i : Fin n) (r t : ℝ)
    {x : Space n} (hx : x ∈ base i t) :
    B K i (r • x) - B K i x ≤ retention (gainSet K (others i) r t) i x := by
  have hsub : lineSet K i (r • x) ⊆ lineSet K i x ∪ lineSet (gainSet K (others i) r t) i x := by
    intro u hu
    by_cases h : Function.update x i u ∈ K
    · exact Or.inl h
    have he : shrink (others i) r (Function.update x i u) = Function.update (r • x) i u := by
      ext j
      by_cases hj : j = i <;> simp [others,shrink,hj]
    refine Or.inr ⟨?_,h,?_⟩
    · intro j hj
      have hj' := (Finset.mem_erase.mp hj).1
      simpa [hj'] using hx j hj'
    rw [he]
    exact hu
  rw [← retention_inside hK,sub_le_iff_le_add',retention,retention,retention]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem retained_int {S : Set (Space n)} (hS : MeasurableSet S) (i : Fin n) :
    Integrable (retention S i) (Face.μ n) ∧
    (∫ x, retention S i x ∂Face.μ n) = (Face.μ n).real S := by
  have he := average_line hS i (f := fun _ => 1) measurable_const (integrable_const _) (fun _ _ => rfl)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at he
  refine ⟨bound_int (retention_meas hS i) (C := 1) ?_,he.symm⟩
  intro x
  have h := retention_range S i x
  rw [abs_of_nonneg h.1]; exact h.2

theorem inner_base (hK : Inside K) (hc : contacts K) (i : Fin n)
    {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) (hb : 1/2 ≤ r^n) :
    (1-r)^2 * (∫ x, missBase K i (1-r) x ∂Face.μ n) ≤ 14*M K := by
  have ht := sub_pos.mpr hr'
  let S := gainSet K (others i) r (1-r)
  have h₁ : (1-r)*(∫ x, missBase K i (1-r) x ∂Face.μ n) ≤ (Face.μ n).real S := by
    obtain ⟨hi,he⟩ := retained_int (gainSet_meas hK i r (1-r)) i
    rw [← integral_const_mul]
    refine (integral_mono ((missBase_int hK i _).const_mul _) hi ?_).trans_eq he
    intro x
    by_cases hx : x ∈ base i (1-r) ∩ {z | 0 < B K i z}
    · refine le_trans ?_ (gain_B hK i r (1-r) hx.1)
      change (1-r)*missBase K i (1-r) x ≤ _
      rw [missBase,indicator_of_mem hx]
      linarith [B_contract hK hc i (show 0 < B K i x from hx.2) (by linarith : 0 ≤ r) hr'.le]
    change (1-r)*missBase K i (1-r) x ≤ _
    rw [missBase,indicator_of_notMem hx,mul_zero]
    exact measureReal_nonneg
  have h₂ := (gainSet_bound hK (others i) hr hr'.le hb ht.le (by linarith)).2
  apply (mul_le_mul_iff_right₀ ht).mp
  unfold S at h₁
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-r))]

theorem base_split (hK : Inside K) (hc : contacts K) (i : Fin n)
    {r : ℝ} (hr : 1/2 ≤ r) (hr' : r < 1) (hb : 1/2 ≤ r^n) (t : ℝ) :
    (∫ x, missBase K i t x ∂Face.μ n) ≤ (Face.μ n).real (gainSet K (others i) r t) +
      2 * ∫ x, missBase K i (1-r) x ∂Face.μ n := by
  have hr₀ : 0 < r := by linarith
  let g := missBase K i (1-r)
  have hg := missBase_int hK i (1-r)
  have hm := missBase_meas hK i (1-r)
  have hg₀ : ∀ x, 0 ≤ g x := fun x => (missBase_bounds hK i _ x).1
  have hi : Integrable (fun x => g (r • x)) (Face.μ n) := by
    refine bound_int (hm.comp (measurable_const_smul r)) (C := 1) (fun x => ?_)
    have h := missBase_bounds hK i (1-r) (r • x)
    rw [abs_of_nonneg h.1]; exact h.2
  obtain ⟨hj,he⟩ := retained_int (gainSet_meas hK i r t) i
  refine le_trans ?_ (add_le_add he.le (contract_integral hr₀ hr'.le hb hm hg hg₀))
  rw [← integral_add hj hi]
  refine integral_mono_ae (missBase_int hK i t) (hj.add hi) ?_
  filter_upwards [Face.ae_cube n] with x hx
  change missBase K i t x ≤ retention (gainSet K (others i) r t) i x + g (r • x)
  by_cases hz : x ∈ base i t ∩ {z | 0 < B K i z}
  · have hz' : (r • x) ∈ base i (1-r) ∩ {z | 0 < B K i z} := by
      refine ⟨fun j _ => ?_,?_⟩
      · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hr₀,sub_sub_cancel]
        exact mul_le_of_le_one_right hr₀.le (cube_mem.mp hx j)
      · have h := B_contract hK hc i (show 0 < B K i x from hz.2) hr₀.le hr'.le
        change 0 < B K i (r • x)
        nlinarith [(hK.range i x).1]
    unfold g missBase
    rw [indicator_of_mem hz,indicator_of_mem hz']
    linarith [gain_B hK i r t hz.1]
  rw [missBase,indicator_of_notMem hz]
  exact add_nonneg measureReal_nonneg (hg₀ _)

theorem base_control (hK : Inside K) (hc : contacts K) (i : Fin n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ht'' : D t ≤ 1/(n:ℝ)^2) :
    D t * (∫ x, missBase K i t x ∂Face.μ n) ≤ 126 * M K := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from Fin.pos i)
  have hn' : 0 < (n:ℝ) := by linarith
  let r := 1 - 1/(2*(n:ℝ))
  have hr : 1/2 ≤ r := by
    unfold r
    have h : 1/(2*(n:ℝ)) ≤ 1/2 := by gcongr; linarith
    linarith
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  have hb : 1/2 ≤ r^n := by
    have h := pow_width (by linarith : 0 ≤ r) n
    rw [show (n:ℝ)*(1-r) = 1/2 by unfold r; field_simp; ring] at h
    linarith
  have he : 1/(n:ℝ)^2 = 4*(1-r)^2 := by unfold r; rw [sub_sub_cancel]; field_simp; ring
  have h₁ := (gainSet_bound hK (others i) hr hr'.le hb ht ht').1
  have h₂ := inner_base hK hc i hr hr' hb
  have h₃ := mul_le_mul_of_nonneg_left (base_split hK hc i hr hr' hb t) (D_nonneg ht ht')
  have h₄ := mul_le_mul_of_nonneg_right (ht''.trans_eq he)
    (show 0 ≤ ∫ x, missBase K i (1-r) x ∂Face.μ n from
      integral_nonneg fun x => (missBase_bounds hK i _ x).1)
  linarith

end Midpoint
