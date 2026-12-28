-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DropSum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {ι : Type} {s : Space n}

theorem offset_volume (hs : ∀ i, |s i| < 1) (T : Set (Space n)) :
    vol (offset s '' T) = radiusProduct s * vol T := by
  let L := diagonal (fun i => 1-|s i|) (fun i => sub_pos.mpr (hs i))
  have hl : |LinearMap.det L.toLinearMap| = radiusProduct s := by
    have h : vol (lens (cube n) s) = vol (L '' cube n) := by rw [offset_cube hs]; rfl
    rw [lens_cube_vol hs,RadialGap.vol_image,cube_vol] at h
    exact mul_right_cancel₀ (by positivity : (2:ℝ)^n ≠ 0) (h.symm.trans (mul_comm _ _))
  change vol (L '' T) = _
  rw [RadialGap.vol_image,hl]

def endpointFail (s : Space n) (A : Set (Space n)) := {z | s + offset s z ∈ A}

theorem endpointFail_meas (s : Space n) {A : Set (Space n)} (ha : MeasurableSet A) :
    MeasurableSet (endpointFail s A) :=
  ha.preimage (show Measurable (fun z => s + offset s z) by unfold offset; fun_prop)

theorem endpoint_density (hs : ∀ i, |s i| < 1) {A : Set (Space n)} (ha : MeasurableSet A) :
    radiusProduct s * (Face.μ n).real (endpointFail s A) ≤ (Face.μ n).real A := by
  have hu : offset s '' (cube n ∩ endpointFail s A) ⊆
      (fun z => z+s) ⁻¹' (cube n ∩ A) := by
    rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    rw [mem_preimage,add_comm]
    exact ⟨(cube_endpoints hs hz).1,h⟩
  have h := measure_mono (μ := volume) hu
  rw [measure_preimage_add_right] at h
  have hv := ENNReal.toReal_mono
    (measure_ne_top_of_subset inter_subset_left (cube_body n).compact.measure_lt_top.ne) h
  rw [cube_measureReal (endpointFail_meas _ ha),cube_measureReal ha, ← mul_div_assoc,
    ← offset_volume hs]
  exact div_le_div_of_nonneg_right hv (by positivity)

theorem EventList.miss_density (E : EventList n ι) (e : ι) (hs : ∀ i, |s i| < 1) :
    radiusProduct s * E.miss e s ≤ 2 * E.prob e := by
  have h : E.denied e s = endpointFail s (E.fail e) ∪
      Neg.neg ⁻¹' endpointFail s (E.fail e) := by
    ext z
    have he : offset s (-z) = -offset s z := by ext; simp [offset]
    simp [denied,cubePair,endpointFail,he,sub_eq_add_neg]
  rw [miss,h,prob]
  refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (radiusProduct_pos hs).le).trans ?_
  rw [preimage_real (cube_reflect n) (endpointFail_meas s (E.measurable e))]
  linarith only [endpoint_density hs (E.measurable e)]

def singularEdge (t : ℝ) := (1-|t|)^(-(3/2):ℝ)

theorem singularEdge_int : Integrable singularEdge triangular := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (1-|t|)) := by fun_prop
  rw [triangular,integrable_withDensity_iff_integrable_smul' hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hh := (integrable_indicator_iff measurableSet_Icc).mpr edge_integrable
  refine hh.mono' (by unfold singularEdge; fun_prop) ?_
  filter_upwards with t
  rw [smul_eq_mul,Real.norm_eq_abs,ENNReal.toReal_ofReal']
  by_cases h : t ∈ Icc (-1:ℝ) 1
  · have hx : |t| ≤ 1 := abs_le.mpr h
    rw [indicator_of_mem h,max_eq_left (sub_nonneg.mpr hx)]
    rcases hx.eq_or_lt with he|he
    · rw [he,sub_self,zero_mul,abs_zero]
      positivity
    have hp := sub_pos.mpr he
    rw [singularEdge,mul_comm,← Real.rpow_add_one hp.ne']
    rw [abs_of_nonneg (by positivity : 0 ≤ (1-|t|)^(-(3/2)+1:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge hp (sub_le_self _ (abs_nonneg _)) (by norm_num)
  have hx : 1 ≤ |t| := le_of_not_ge fun ht => h (abs_le.mp ht)
  rw [indicator_of_notMem h,max_eq_right (sub_nonpos.mpr hx),zero_mul,abs_zero]

def edgeOn (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :=
  if i ∈ S then singularEdge t else 1

def edgeProd (S : Finset (Fin n)) (s : Space n) := ∏ i, edgeOn S i (s i)

theorem edgeProd_int (S : Finset (Fin n)) : Integrable (edgeProd S) (centers n) := by
  have hi (i : Fin n) : Integrable (edgeOn S i) triangular := by
    unfold edgeOn
    by_cases h : i ∈ S
    · simp only [ite_eq_left h]; exact singularEdge_int
    simp only [ite_eq_right h]; exact integrable_const _
  exact Integrable.fintype_prod (f := edgeOn S) hi

theorem edgeProd_integral (S : Finset (Fin n)) :
    (∫ s, edgeProd S s ∂centers n) = (∫ t, singularEdge t ∂triangular)^S.card := by
  unfold edgeProd
  rw [centers,integral_fintype_prod_eq_prod (edgeOn S)]
  have he (i : Fin n) : (∫ t, edgeOn S i t ∂triangular) =
      if i ∈ S then (∫ t, singularEdge t ∂triangular) else 1 := by
    by_cases h : i ∈ S <;> simp [h,edgeOn]
  simp_rw [he]
  rw [← Finset.prod_filter]
  simp

theorem EventList.miss_local_bound (E : EventList n ι) (e : ι) (hs : ∀ i, |s i| < 1) :
    E.miss e s ^ (3/2:ℝ) ≤ (2*E.prob e) ^ (3/2:ℝ) * edgeProd (E.site e) s := by
  let w : Space n := fun i => if i ∈ E.site e then s i else 0
  have hw (i) : |w i| < 1 := by
    by_cases h : i ∈ E.site e <;> simp [w,h,hs]
  have hr := radiusProduct_pos hw
  have h : E.miss e s ≤ 2*E.prob e / radiusProduct w := by
    rw [E.miss_reads e s w (by intro i hi; simp [w,hi]),le_div_iff₀ hr,mul_comm]
    exact E.miss_density e hw
  have he : edgeProd (E.site e) s = radiusProduct w ^ (-(3/2):ℝ) := by
    have ht (i) : edgeOn (E.site e) i (s i) = (1-|w i|)^(-(3/2):ℝ) := by
      by_cases h : i ∈ E.site e <;> simp [w,h,edgeOn,singularEdge]
    unfold edgeProd radiusProduct
    simp_rw [ht]
    suffices ∀ J : Finset (Fin n), (∏ i ∈ J, (1-|w i|)^(-(3/2):ℝ)) =
        (∏ i ∈ J, (1-|w i|))^(-(3/2):ℝ) from this _
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,Real.mul_rpow
        (sub_nonneg.mpr (hw i).le) (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hw j).le)]
  have hp := E.prob_nonneg e
  refine (Real.rpow_le_rpow ((E.miss_unit e).lo _) h (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
  rw [he,Real.rpow_neg hr.le,Real.div_rpow (by positivity) hr.le,div_eq_mul_inv]

def edgeConstant (k : ℕ) :=
  (2:ℝ)^(3/2:ℝ) * (max 1 (∫ t, singularEdge t ∂triangular)) ^ k

theorem rawMoment_bound {k : ℕ} (E : EventList n ι) (e : ι) (hk : (E.site e).card ≤ k) :
    E.rawMoment e ≤ edgeConstant k * (E.prob e)^(3/2:ℝ) := by
  have hp := E.prob_nonneg e
  have ht := integral_mono_ae ((E.miss_unit e).rpow (by norm_num : (0:ℝ) ≤ 3/2)).int
    ((edgeProd_int (E.site e)).const_mul ((2*E.prob e)^(3/2:ℝ)))
    (center_ae.mono fun _ hs => E.miss_local_bound e hs)
  rw [integral_const_mul,edgeProd_integral,Real.mul_rpow (by norm_num) hp] at ht
  have he : 0 ≤ ∫ t, singularEdge t ∂triangular :=
    integral_nonneg_of_ae (triangular_ae.mono fun t h => Real.rpow_nonneg (sub_nonneg.mpr h.le) _)
  refine ht.trans ?_
  rw [edgeConstant, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ he (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hk))
      (by positivity)) (by positivity)

def sparseWidth (k b : ℕ) : ℝ := 1 + ((k*b:ℕ):ℝ) + b

def momentConstant (k b : ℕ) :=
  let D := sparseWidth k b
  D^2 * k * (8 * (4 + 32*D^3)) * edgeConstant k

theorem momentConstant_nonneg (k b : ℕ) : 0 ≤ momentConstant k b := by
  unfold momentConstant sparseWidth edgeConstant
  positivity

theorem sparse_moment_sum [DecidableEq ι] [Fintype ι] {k b : ℕ} {E : EventList n ι}
    (h : SparseRegime E k b) :
    (∑ i, E.lineExpense i) ≤ momentConstant k b * ∑ e, E.prob e ^ (3/2:ℝ) := by
  let D := sparseWidth k b
  have hd : 1 ≤ D := by unfold D sparseWidth; linarith [Nat.cast_nonneg (α := ℝ) b, Nat.cast_nonneg (α := ℝ) (k*b)]
  have hD : ((k*b:ℕ):ℝ) ≤ D := by unfold D sparseWidth; linarith [Nat.cast_nonneg (α := ℝ) b]
  have hb : (b:ℝ) ≤ D := by unfold D sparseWidth; linarith [Nat.cast_nonneg (α := ℝ) (k*b)]
  refine (h.sum_expense hd hD hb).trans ?_
  unfold momentConstant
  dsimp only
  rw [mul_assoc _ (edgeConstant k)]
  apply mul_le_mul_of_nonneg_left _ (by unfold D sparseWidth; positivity)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ => rawMoment_bound E e (h.size e)

end Midpoint
