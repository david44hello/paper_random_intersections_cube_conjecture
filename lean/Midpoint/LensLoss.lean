-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LocalExpansion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)} {s : Space n}

theorem lens_hole_volume (hK : Body K) (hq : K ⊆ cube n) (s : Space n) :
    vol (lens (cube n) s) - vol (lens K s) ≤ 2 * (2^n * loss K) := by
  let A := cube n \ K
  have hsub : lens (cube n) s \ lens K s ⊆
      ((fun x => x+s) ⁻¹' A) ∪ ((fun x => x+ -s) ⁻¹' A) := by
    rintro x ⟨⟨h₁,h₂⟩,h⟩
    by_cases hx : x+s ∈ K
    · exact Or.inr ⟨h₂,fun hx' => h ⟨hx,hx'⟩⟩
    · exact Or.inl ⟨h₁,hx⟩
  have he := (measure_mono (μ := volume) hsub).trans (measure_union_le _ _)
  rw [measure_preimage_add_right,measure_preimage_add_right] at he
  have ha : volume A ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset (cube_body n).compact.measure_lt_top.ne
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha,ha⟩) he
  rw [ENNReal.toReal_add ha ha] at hle
  have hm : MeasurableSet (lens K s) :=
    (hK.compact.measurableSet.preimage (measurable_id.add measurable_const)).inter
      (hK.compact.measurableSet.preimage (measurable_id.sub measurable_const))
  have hq' : lens K s ⊆ lens (cube n) s := fun _ h => ⟨hq h.1,hq h.2⟩
  have hvol : vol A = 2^n * loss K := by
    unfold vol A
    rw [measureReal_sdiff hq hK.compact.measurableSet
      (cube_body n).compact.measure_lt_top.ne]
    change vol (cube n) - vol K = _
    rw [cube_vol,loss]
    field_simp
  rw [vol,vol,← measureReal_sdiff hq' hm (measure_ne_top_of_subset
    (lens_subset (cube_body n).convex s) (cube_body n).compact.measure_lt_top.ne),← hvol,two_mul]
  exact hle

def radiusProduct (s : Space n) := ∏ i, (1-|s i|)

theorem radiusProduct_pos (hs : ∀ i, |s i| < 1) : 0 < radiusProduct s :=
  Finset.prod_pos fun i _ => sub_pos.mpr (hs i)

theorem lens_cube_vol (hs : ∀ i, |s i| < 1) :
    vol (lens (cube n) s) = 2^n * radiusProduct s := by
  have he : lens (cube n) s = Icc (fun i => -(1-|s i|)) (fun i => 1-|s i|) := by
    ext x
    rw [mem_lens_cube_iff]
    simp only [abs_le,forall_and,mem_Icc,Pi.le_def]
  rw [he,vol,Measure.real,Real.volume_Icc_pi_toReal (by
    intro i
    change -(1-|s i|) ≤ 1-|s i|
    linarith [hs i])]
  simp_rw [sub_neg_eq_add,← two_mul]
  simp [Finset.prod_mul_distrib,radiusProduct]

theorem rejected_density_le (hK : Body K) (hq : K ⊆ cube n) (hs : ∀ i, |s i| < 1) :
    radiusProduct s * rejected K s ≤ 2 * loss K := by
  have h := lens_hole_volume hK hq s
  rw [lens_cube_vol hs] at h
  have hp := radiusProduct_pos hs
  rw [rejected,← lens_ratio hK hq hs,lens_cube_vol hs,mul_sub,mul_one,
    show radiusProduct s * (vol (lens K s) / (2^n * radiusProduct s)) =
      vol (lens K s) / 2^n by field_simp]
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith

end Midpoint
