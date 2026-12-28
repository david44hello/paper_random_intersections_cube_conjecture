-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Grid

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

/-- The increasing map S sends the weighted interval to the uniform one.
K bounds the derivative of the inverse in arctanh coordinates. -/
structure MarginalMap (w : ℝ → ℝ) (K : ℝ) where
  S : ℝ → ℝ
  c : ℝ
  hc : 0 < c
  hk : 1 ≤ K
  cw : Continuous w
  hw : ∀ t, 0 ≤ w t
  hp : ∀ t, |t| < 1 → 0 < w t
  hd : ∀ t, HasDerivAt S (c * w t) t
  left : S (-1) = -1
  right : S 1 = 1
  bound : ∀ t, |t| < 1 → 1 - S t ^ 2 ≤ K * (c * w t) * (1-t^2)

namespace MarginalMap
variable {w : ℝ → ℝ} {K : ℝ} (m : MarginalMap w K)

theorem cont : Continuous m.S := continuous_iff_continuousAt.mpr fun t => (m.hd t).continuousAt

theorem strict : StrictMonoOn m.S (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) m.cont.continuousOn ?_
  rw [interior_Icc]
  intro t ht
  rw [(m.hd t).deriv]
  exact mul_pos m.hc (m.hp t (abs_lt.mpr ht))

theorem maps : MapsTo m.S (Icc (-1) 1) (Icc (-1) 1) := by
  intro t ht
  constructor
  · exact m.left ▸ m.strict.monotoneOn (left_mem_Icc.mpr (by norm_num)) ht ht.1
  · exact m.right ▸ m.strict.monotoneOn ht (right_mem_Icc.mpr (by norm_num)) ht.2

theorem inverse :
    ∃ T : ℝ → ℝ, Continuous T ∧ MapsTo T (Icc (-1) 1) (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, m.S (T t) = t) ∧ ∀ t ∈ Icc (-1) 1, T (m.S t) = t := by
  let I := Icc (-1:ℝ) 1
  let f : I → I := fun x => ⟨m.S x, m.maps x.property⟩
  have hb : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (m.strict.injOn x.property y.property
      (congrArg Subtype.val he)), fun x => ?_⟩
    have h := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) m.cont.continuousOn
    rw [m.left,m.right] at h
    obtain ⟨y,hy,he⟩ := h x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  let e : I ≃ₜ I := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
    (show Continuous f from (m.cont.comp continuous_subtypeVal).subtype_mk _)
  have hle : (-1:ℝ) ≤ 1 := by norm_num
  refine ⟨fun t => (e.symm (projIcc _ _ hle t)).val,
    continuous_subtypeVal.comp (e.symm.continuous.comp continuous_projIcc),
    fun _ _ => Subtype.property _, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [projIcc_of_mem hle ht]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)
  · intro t ht
    dsimp only
    rw [projIcc_of_mem hle (m.maps ht)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨t,ht⟩)

def T := m.inverse.choose
theorem cT : Continuous m.T := m.inverse.choose_spec.1
theorem inv {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : m.S (m.T t) = t :=
  m.inverse.choose_spec.2.2.1 t ht
theorem inv' {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : m.T (m.S t) = t :=
  m.inverse.choose_spec.2.2.2 t ht

theorem inner {t : ℝ} (ht : |t| < 1) : |m.T t| < 1 := by
  have hu := abs_lt.mp ht
  have hh := abs_le.mp ht.le
  have hm : m.T t ∈ Icc (-1:ℝ) 1 := m.inverse.choose_spec.2.1 hh
  have hv := m.inv hh
  rw [abs_lt]
  constructor
  · apply lt_of_le_of_ne hm.1
    intro he
    rw [← he,m.left] at hv
    linarith [hu.1]
  · apply lt_of_le_of_ne hm.2
    intro he
    rw [he,m.right] at hv
    linarith [hu.2]

theorem dT {t : ℝ} (ht : |t| < 1) : HasDerivAt m.T (m.c * w (m.T t))⁻¹ t := by
  apply HasDerivAt.of_local_left_inverse m.cT.continuousAt (m.hd _)
    (mul_pos m.hc (m.hp _ (m.inner ht))).ne'
  filter_upwards [Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with u hu
  exact m.inv hu

def pull (i : Fin n) (x : Space n) := Function.update x i (m.T (x i))
theorem cpull (i : Fin n) : Continuous (m.pull i) := by
  apply continuous_pi
  intro j
  by_cases he : j = i
  · subst j; simp only [pull,Function.update_self]; exact m.cT.comp (continuous_apply _)
  · simp only [pull,Function.update_of_ne he]; fun_prop

theorem change (i : Fin n) {F : Space n → ℝ} (hf : Continuous F) :
    (∫ x, F (m.pull i x) ∂μ n) = m.c * (∫ x, w (x i) * F x ∂μ n) := by
  have hw := m.cw
  rw [← integral_const_mul, ← sub_eq_zero,
    ← integral_sub (int (F := fun x => F (m.pull i x)) (hf.comp (m.cpull i))) (int (by fun_prop))]
  apply slice_zero i ((hf.comp (m.cpull i)).sub (by fun_prop))
  intro x _ hi
  let y := ray x (e i)
  let g := fun t => F (m.pull i (y t))
  have hy : Continuous y := by unfold y ray; fun_prop
  have hg : Continuous g := hf.comp ((m.cpull i).comp hy)
  have hj := intervalIntegral.integral_comp_mul_deriv (a := -1) (b := 1)
    (fun u _ => m.hd u) (continuous_const.mul hw).continuousOn hg
  rw [m.left,m.right] at hj
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : m.pull i (y (m.S t)) = y t := by
    ext j
    by_cases hji : j = i
    · subst j; simp only [pull,Function.update_self,y,ray_i hi,m.inv' ht]
    · simp [pull,y,ray,e,hji]
  change (∫ t in (-1:ℝ)..1, g t - m.c * (w (y t i) * F (y t))) = 0
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← hj, sub_eq_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro t ht
  simp only [Function.comp_apply,g,he t ht, show y t i = t from ray_i hi _]
  ring
end MarginalMap

end Face
end CubeLocal
