-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {K P : Set (Space n)}

private lemma body_vol_pos (hK : Body K) : 0 < vol K := by
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK.interiorNonempty).trans_le
      (measure_mono interior_subset)
  exact ENNReal.toReal_pos hpos.ne' hK.compact.measure_lt_top.ne

private lemma integrable_indicator_const_of_lt_top {s : Set (Space n)} (hs : MeasurableSet s)
    (hfin : volume s < ∞) (c : ℝ) :
    Integrable (s.indicator fun _ => c) volume := by
  rw [integrable_indicator_iff hs]
  haveI : IsFiniteMeasure (volume.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact integrable_const c

private lemma integral_indicator_const_eq {s : Set (Space n)} (hs : MeasurableSet s) (c : ℝ) :
    (∫ x, s.indicator (fun _ => c) x) = vol s * c := by
  rw [integral_indicator hs]
  exact (setIntegral_const c).trans (smul_eq_mul _ _)

private lemma vol_mono {A B : Set (Space n)} (hAB : A ⊆ B) (hBfin : volume B < ∞) :
    vol A ≤ vol B :=
  ENNReal.toReal_mono hBfin.ne (measure_mono hAB)

private lemma vol_sub_inter {A B : Set (Space n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume A < ∞) :
    vol A - vol (A ∩ B) = vol (A \ B) := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 => hx2.2 hx1.2
  have hunion : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_diff]
    tauto
  have hmeas : volume A = volume (A ∩ B) + volume (A \ B) := by
    rw [← measure_union hdisj (hA.diff hB), hunion]
  have h1 : volume (A ∩ B) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hAfin).ne
  have h2 : volume (A \ B) ≠ ∞ := ((measure_mono diff_subset).trans_lt hAfin).ne
  have hadd : vol A = vol (A ∩ B) + vol (A \ B) := by
    change (volume A).toReal = (volume (A ∩ B)).toReal + (volume (A \ B)).toReal
    rw [hmeas, ENNReal.toReal_add h1 h2]
  linarith

theorem tv_unif_overlap (hK : Body K) (hP : Body P) :
    tv (unif K) (unif P) = 1 - vol (K ∩ P) / max (vol K) (vol P) := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hPm : MeasurableSet P := hP.compact.isClosed.measurableSet
  have hKfin : volume K < ∞ := hK.compact.measure_lt_top
  have hPfin : volume P < ∞ := hP.compact.measure_lt_top
  have hKPfin : volume (K ∩ P) < ∞ := (measure_mono inter_subset_left).trans_lt hKfin
  have hKpos : 0 < vol K := body_vol_pos hK
  have hPpos : 0 < vol P := body_vol_pos hP
  have habs : ∀ x, |unif K x - unif P x| = unif K x + unif P x - 2 * min (unif K x) (unif P x) := by
    intro x
    rcases le_total (unif K x) (unif P x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  let g : Space n → ℝ := (K ∩ P).indicator (fun _ => (max (vol K) (vol P))⁻¹)
  have hmin : ∀ x, min (unif K x) (unif P x) = g x := by
    intro x
    by_cases hxK : x ∈ K <;> by_cases hxP : x ∈ P
    · have hxKP : x ∈ K ∩ P := ⟨hxK, hxP⟩
      have hval : min (vol K)⁻¹ (vol P)⁻¹ = (max (vol K) (vol P))⁻¹ := by
        rcases le_total (vol K) (vol P) with h | h
        · rw [max_eq_right h, min_eq_right (inv_anti₀ hKpos h)]
        · rw [max_eq_left h, min_eq_left (inv_anti₀ hPpos h)]
      simpa [g, unif, hxK, hxP, hxKP] using hval
    · have hxKP : x ∉ K ∩ P := fun hx => hxP hx.2
      simpa [g, unif, hxK, hxP, hxKP] using min_eq_right (inv_nonneg.mpr hKpos.le)
    · have hxKP : x ∉ K ∩ P := fun hx => hxK hx.1
      simpa [g, unif, hxK, hxP, hxKP] using min_eq_left (inv_nonneg.mpr hPpos.le)
    · have hxKP : x ∉ K ∩ P := fun hx => hxK hx.1
      simp [g, unif, hxK, hxP, hxKP]
  have hK_int : Integrable (unif K) volume :=
    integrable_indicator_const_of_lt_top hKm hKfin (vol K)⁻¹
  have hP_int : Integrable (unif P) volume :=
    integrable_indicator_const_of_lt_top hPm hPfin (vol P)⁻¹
  have hg_int : Integrable g volume :=
    integrable_indicator_const_of_lt_top (hKm.inter hPm) hKPfin (max (vol K) (vol P))⁻¹
  have hadd_int : Integrable (fun x => unif K x + unif P x) volume := hK_int.add hP_int
  have hmul_int : Integrable (fun x => 2 * g x) volume := hg_int.const_mul 2
  have hK_val : (∫ x, unif K x) = 1 := by
    rw [unif, integral_indicator_const_eq hKm, mul_inv_cancel₀ hKpos.ne']
  have hP_val : (∫ x, unif P x) = 1 := by
    rw [unif, integral_indicator_const_eq hPm, mul_inv_cancel₀ hPpos.ne']
  have hg_val : (∫ x, g x) = vol (K ∩ P) / max (vol K) (vol P) := by
    change (∫ x, (K ∩ P).indicator (fun _ => (max (vol K) (vol P))⁻¹) x) =
      vol (K ∩ P) / max (vol K) (vol P)
    rw [integral_indicator_const_eq (hKm.inter hPm), div_eq_mul_inv]
  have hfun : (fun x => |unif K x - unif P x|) = fun x => (unif K x + unif P x) - 2 * g x := by
    funext x
    rw [habs x, hmin x]
  rw [tv, hfun, integral_sub hadd_int hmul_int, integral_add hK_int hP_int, integral_const_mul,
    hK_val, hP_val, hg_val]
  ring

theorem tv_unif_le_symmdiff (hK : Body K) (hP : Body P) :
    tv (unif K) (unif P) ≤ vol ((K \ P) ∪ (P \ K)) / vol P := by
  have hKm : MeasurableSet K := hK.compact.isClosed.measurableSet
  have hPm : MeasurableSet P := hP.compact.isClosed.measurableSet
  have hKfin : volume K < ∞ := hK.compact.measure_lt_top
  have hPfin : volume P < ∞ := hP.compact.measure_lt_top
  have hPpos : 0 < vol P := body_vol_pos hP
  have hMpos : 0 < max (vol K) (vol P) := lt_of_lt_of_le hPpos (le_max_right _ _)
  have hSDfin : volume ((K \ P) ∪ (P \ K)) < ∞ :=
    (measure_union_le (K \ P) (P \ K)).trans_lt
      (ENNReal.add_lt_top.mpr
        ⟨(measure_mono diff_subset).trans_lt hKfin, (measure_mono diff_subset).trans_lt hPfin⟩)
  have hMsub : max (vol K) (vol P) - vol (K ∩ P) ≤ vol ((K \ P) ∪ (P \ K)) := by
    rcases le_total (vol K) (vol P) with h | h
    · rw [max_eq_right h, inter_comm K P, vol_sub_inter hPm hKm hPfin]
      exact vol_mono subset_union_right hSDfin
    · rw [max_eq_left h, vol_sub_inter hKm hPm hKfin]
      exact vol_mono subset_union_left hSDfin
  rw [tv_unif_overlap hK hP]
  have h1 : 1 - vol (K ∩ P) / max (vol K) (vol P) =
      (max (vol K) (vol P) - vol (K ∩ P)) / max (vol K) (vol P) := by
    rw [sub_div, div_self hMpos.ne']
  rw [h1]
  calc (max (vol K) (vol P) - vol (K ∩ P)) / max (vol K) (vol P)
      ≤ vol ((K \ P) ∪ (P \ K)) / max (vol K) (vol P) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hMsub (inv_nonneg.mpr hMpos.le)
    _ ≤ vol ((K \ P) ∪ (P \ K)) / vol P := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hPpos (le_max_right _ _)) ENNReal.toReal_nonneg

end CubeLocal
