-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Midpoint.BoxMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Pointwise
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {t : Space n}

def cap (t : Space n) (i : Fin n) := t i + (1-t i)/(8*n)

def strip (t : Space n) (i : Fin n) : Set ℝ := Ioc (t i) (cap t i)

def truncated (K : Set (Space n)) (t : Space n) (i : Fin n) (s : ℝ) : Set (Space n) :=
  {x | Function.update x i s ∈ K ∧ ∀ j, j ≠ i → |x j| ≤ t j}

theorem truncated_meas (hK : Inside K) (t : Space n) (i : Fin n) (s : ℝ) :
    MeasurableSet (truncated K t i s) := by
  have he : truncated K t i s = (fun x => Function.update x i s) ⁻¹' K ∩
      ⋂ j, ⋂ _ : j ≠ i, {x | |x j| ≤ t j} := by
    ext x; simp [truncated]
  rw [he]
  exact (hK.body.compact.measurableSet.preimage (by fun_prop)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply j).abs measurable_const)

theorem strip_bounds (ht : QuartileBox K t) (i : Fin n) :
    t i ≤ cap t i ∧ cap t i ≤ 1 := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i))
  have hb := (ht.range i).2
  unfold cap
  exact ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hb) (by positivity)),
    by linarith [div_le_self (sub_nonneg.mpr hb) (by linarith : (1:ℝ) ≤ 8*n)]⟩

theorem strip_scale (ht : QuartileBox K t) (i : Fin n) {s : ℝ} (hs : s ∈ strip t i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 7/8 ≤ r^n ∧ r * t i + (1-r) = s := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Fin.pos i))
  have hn' : 0 < (n:ℝ) := by linarith
  have ht' := hs.1.trans_le (hs.2.trans (strip_bounds ht i).2)
  let u := (s-t i)/(1-t i)
  have hu : 0 < u := div_pos (sub_pos.mpr hs.1) (sub_pos.mpr ht')
  have hu' : u ≤ 1/(8*n) := by
    unfold u
    rw [div_le_div_iff₀ (sub_pos.mpr ht') (by positivity : (0:ℝ) < 8*n)]
    have h := hs.2
    unfold cap at h
    linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 8*n)).mp
      (show s-t i ≤ (1-t i)/(8*n) by linarith)]
  have hu'' := hu'.trans (div_le_self (by norm_num) (by linarith : (1:ℝ) ≤ 8*n))
  refine ⟨1-u,by linarith,by linarith,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : (0:ℝ) < 8*n)).mp hu'
    rw [sub_eq_add_neg]
    exact le_trans (by nlinarith) (one_add_mul_le_pow (by linarith : -2 ≤ -u) n)
  · have h := div_mul_cancel₀ (s-t i) (sub_pos.mpr ht').ne'
    change u * (1-t i) = _ at h
    linarith

theorem mass_smul_le {S T : Set (Space n)} {r : ℝ} (hr : 0 ≤ r)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : ∀ x ∈ cube n ∩ S, r • x ∈ cube n ∩ T) :
    r^n * (Face.μ n).real S ≤ (Face.μ n).real T := by
  have hsub : r • (cube n ∩ S) ⊆ cube n ∩ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hvol := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset inter_subset_left (cube_body n).compact.measure_lt_top.ne)
  rw [Measure.real,Measure.addHaar_smul_of_nonneg _ hr,Module.finrank_pi,
    Fintype.card_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hvol
  rw [cube_measureReal hS,cube_measureReal hT,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hvol (by positivity)

theorem truncated_lower (hK : Inside K) (hc : contacts K) (ht : QuartileBox K t)
    (hR : 9/10 ≤ (Face.μ n).real (quartBox t)) (i : Fin n) {s : ℝ} (hs : s ∈ strip t i) :
    1/2 ≤ (Face.μ n).real (truncated K t i s) := by
  let E := {x | t i ≤ B K i x}
  have hm : MeasurableSet E := measurableSet_le measurable_const (B_meas hK.body i)
  have h₀ : 13/20 ≤ (Face.μ n).real (E ∩ quartBox t) := by
    have hh := measureReal_union_add_inter (μ := Face.μ n) (s := E) (quartBox_meas t)
    have he : 3/4 ≤ (Face.μ n).real E := ht.above i
    linarith [show (Face.μ n).real (E ∪ quartBox t) ≤ 1 from measureReal_le_one]
  obtain ⟨r,hr,hr',hp,he⟩ := strip_scale ht i hs
  refine le_trans ((show (1:ℝ)/2 ≤ 7/8*(13/20) by norm_num).trans
    (mul_le_mul hp h₀ (by norm_num) (by positivity))) ?_
  apply mass_smul_le hr (hm.inter (quartBox_meas t)) (truncated_meas hK t i s)
  rintro x ⟨hx,hb,hx'⟩
  have hle (j : Fin n) : |(r • x) j| ≤ |x j| := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_of_le_one_left (abs_nonneg _) hr'
  refine ⟨cube_mem.mpr fun j => (hle j).trans (cube_mem.mp hx j),?_,
    fun j _ => (hle j).trans (hx' j)⟩
  change t i ≤ B K i x at hb
  have ht0 : 0 < t i := by linarith [(ht.range i).1]
  have hy : Function.update x i (t i) ∈ K := by
    change t i ∈ lineSet K i x
    rcases (hK.shape i x).2 with h | h
    · linarith [h.2]
    rw [h]
    exact ⟨by linarith,hb⟩
  have hv := hK.body.convex hy (hc i) hr (sub_nonneg.mpr hr') (by ring)
  have heq : Function.update (r • x) i s =
      r • Function.update x i (t i) + (1-r) • Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · simpa [hj] using he.symm
    simp [hj]
  rwa [heq]

theorem truncated_upper (hK : Inside K) (ht : QuartileBox K t)
    (i : Fin n) {s : ℝ} (hs : s ∈ strip t i) :
    (Face.μ n).real (truncated K t i s) ≤ 3/4 := by
  let E := {x | B K i x ≤ t i}
  have he : MeasurableSet E := measurableSet_le (B_meas hK.body i) measurable_const
  have hsub : truncated K t i s ⊆ Eᶜ := by
    rintro x ⟨hx,_⟩ h
    change B K i x ≤ t i at h
    change s ∈ lineSet K i x at hx
    rcases (hK.shape i x).2 with hh | hh
    · simp [hh.1] at hx
    rw [hh] at hx
    exact hs.1.not_ge (hx.2.trans h)
  refine (measureReal_mono hsub).trans ?_
  rw [measureReal_compl he,probReal_univ]
  linarith [show 1/4 ≤ (Face.μ n).real E from ht.below i]

end Midpoint
