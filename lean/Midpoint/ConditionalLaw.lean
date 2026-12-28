-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairSections
public import Midpoint.LensBox
public import Midpoint.Erosion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

theorem mass_loss (hK : Body K) (hq : K ⊆ cube n) :
    (Face.μ n).real K = 1 - loss K := by
  rw [← uniform_cube_eq,uniform_restrict (cube_body n),Measure.real,smul_apply,
    Measure.restrict_apply hK.compact.measurableSet,inter_eq_left.mpr hq,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change (vol (cube n))⁻¹ * vol K = _
  rw [cube_vol, loss, sub_sub_cancel,div_eq_inv_mul]

theorem cube_restrict (hK : Body K) (hq : K ⊆ cube n) :
    (Face.μ n).restrict K = (Face.μ n) K • uniform K := by
  have hm : volume K ≠ 0 := by
    intro h
    have hp := hK.vol_pos
    simp [vol,Measure.real,h] at hp
  rw [← uniform_cube_eq,uniform_restrict (cube_body n),Measure.restrict_smul,
    Measure.restrict_restrict hK.compact.measurableSet,inter_eq_left.mpr hq,
    uniform_restrict hK,smul_apply,Measure.restrict_apply hK.compact.measurableSet,
    inter_eq_left.mpr hq,smul_eq_mul,smul_smul,mul_assoc,
    ENNReal.mul_inv_cancel hm hK.compact.measure_lt_top.ne,mul_one]

theorem int_on_body (hK : Body K) (hq : K ⊆ cube n) (f : Space n → ℝ) :
    (∫ x in K, f x ∂Face.μ n) = (1 - loss K) * ∫ x, f x ∂uniform K := by
  rw [cube_restrict hK hq, integral_smul_measure,← mass_loss hK hq]
  rfl

theorem fst_density {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    ((μ.prod ν).restrict S).map Prod.fst = μ.withDensity (fun x => ν (Prod.mk x ⁻¹' S)) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA,Measure.restrict_apply (measurable_fst hA),
    Measure.prod_apply ((measurable_fst hA).inter hS),withDensity_apply _ hA,
    ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ A <;> simp [preimage_inter, indicator, hx,preimage_preimage]

def fiber (K : Set (Space n)) (s : Space n) : Set (Space n) :=
  {z | cubePair (s,z) ∈ K ×ˢ K}

/-- The actual midpoint law, with the normalizing constant moved to the left. -/
theorem midpoint_density (hK : Body K) (hq : K ⊆ cube n) :
    ((Face.μ n) K)^2 • midLaw K =
      (centers n).withDensity (fun s => (Face.μ n) (fiber K s)) := by
  have := uniform_prob hK
  have hS := hK.compact.measurableSet.prod hK.compact.measurableSet
  have he : mid ∘ cubePair (n := n) = Prod.fst := by
    ext p i
    simp [mid,cubePair]
    ring
  calc
    _ = (((Face.μ n).restrict K).prod ((Face.μ n).restrict K)).map mid := by
      rw [cube_restrict hK hq, Measure.prod_smul_left,Measure.prod_smul_right,
        Measure.map_smul _ mid_continuous.measurable.aemeasurable,
        Measure.map_smul _ mid_continuous.measurable.aemeasurable,smul_smul,sq,midLaw]
    _ = _ := by
      rw [Measure.prod_restrict,← (cubePair_preserving n).map_eq,
        Measure.restrict_map cubePair_cont.measurable hS,
        Measure.map_map mid_continuous.measurable cubePair_cont.measurable,he,
        fst_density _ _ (hS.preimage cubePair_cont.measurable)]
      rfl

theorem rescaled_lens (hK : Body K) (hq : K ⊆ cube n) (s : Space n)
    (hs : ∀ i, |s i| < 1) :
    lens K s = offset s '' (cube n ∩ fiber K s) := by
  let r := fun i => 1 - |s i|
  have hr : ∀ i, 0 < r i := fun i => sub_pos.mpr (hs i)
  ext x
  obtain ⟨z,rfl⟩ := (diagonal r hr).surjective x
  change offset s z ∈ lens K s ↔ diagonal r hr z ∈ diagonal r hr '' _
  rw [(diagonal r hr).injective.mem_set_image]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hq' : offset s z ∈ lens (cube n) s := ⟨hq h₁,hq h₂⟩
    refine ⟨cube_mem.mpr (fun i => ?_),?_,?_⟩
    · have h : |r i * z i| ≤ r i := (mem_lens_cube_iff _ _).mp hq' i
      rw [abs_mul,abs_of_pos (hr i)] at h
      exact (mul_le_mul_iff_right₀ (hr i)).mp (by simpa using h)
    · simpa [cubePair,add_comm] using h₁
    · simpa [cubePair] using hK.symm _ h₂
  · rintro ⟨_,h₁,h₂⟩
    exact ⟨by simpa [cubePair,add_comm] using h₁,by simpa [cubePair] using hK.symm _ h₂⟩

theorem fiber_mass (K : Set (Space n)) (s : Space n) :
    (Face.μ n).real (fiber K s) = R₂ K s := by
  rw [R₂_accept]; rfl

end Midpoint
