-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Sections
public import Midpoint.VarianceMix

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K T : Set (Space n)}

structure Inside (K : Set (Space n)) : Prop where
  body : Body K
  sub : K ⊆ cube n
  signs : unconditional K

theorem Inside.shape (h : Inside K) (i : Fin n) (x : Space n) :
    B K i x ∈ Icc (0:ℝ) 1 ∧
    ((lineSet K i x = ∅ ∧ B K i x = 0) ∨ lineSet K i x = Icc (-B K i x) (B K i x)) :=
  lineSet_shape h.body h.sub h.signs i x

theorem Inside.range (h : Inside K) (i : Fin n) (x : Space n) :
    B K i x ∈ Icc (0:ℝ) 1 := (h.shape i x).1

theorem cube_inside (n : ℕ) : Inside (cube n) := by
  refine ⟨cube_body n,Subset.rfl,?_⟩
  intro x hx y hy
  have h : ∀ j, |y j| ≤ 1 := fun j => (hy j).trans_le (Face.bounds hx j).1
  exact ⟨fun j => (abs_le.mp (h j)).1,fun j => (abs_le.mp (h j)).2⟩

theorem cube_B (i : Fin n) {x : Space n} (hx : x ∈ cube n) : B (cube n) i x = 1 := by
  have h : Function.update x i 1 ∈ cube n := by
    have h' (j : Fin n) : |Function.update x i (1:ℝ) j| ≤ 1 := by
      by_cases he : j = i
      · simp [he]
      simpa [he] using (Face.bounds hx j).1
    exact ⟨fun j => (abs_le.mp (h' j)).1,fun j => (abs_le.mp (h' j)).2⟩
  change (1:ℝ) ∈ lineSet (cube n) i x at h
  obtain ⟨hb,he⟩ := (cube_inside n).shape i x
  rcases he with ⟨he,_⟩ | he
  · simp [he] at h
  rw [he] at h
  exact le_antisymm hb.2 h.2

def accept (K T : Set (Space n)) (s : Space n) : ℝ :=
  (Face.μ n).real {z | cubePair (s,z) ∈ K ×ˢ T}

theorem accept_meas (hK : Body K) (hT : Body T) : Measurable (accept K T) :=
  real_section ((hK.compact.measurableSet.prod hT.compact.measurableSet).preimage
    cubePair_cont.measurable)

theorem accept_bound (K T : Set (Space n)) (s : Space n) : |accept K T s| ≤ 1 :=
  (abs_of_nonneg measureReal_nonneg).trans_le measureReal_le_one

theorem R₂_accept (K : Set (Space n)) : R₂ K = accept K K := by
  unfold R₂
  rw [uniform_cube_eq]
  rfl

theorem R₁_accept (K : Set (Space n)) : R₁ K =ᵐ[centers n] accept K (cube n) := by
  filter_upwards [center_ae] with s hs
  rw [R₁,uniform_cube_eq,accept,Measure.real,Measure.real]
  congr 1
  apply measure_congr
  filter_upwards [Face.ae_cube n] with z hz
  exact ⟨fun h => ⟨h,(cube_endpoints hs hz).2⟩,fun h => h.1⟩

theorem cubePair_update (s z : Space n) (i : Fin n) (t v : ℝ) :
    cubePair (Function.update s i t,Function.update z i v) =
      (Function.update (s+offset s z) i (t+(1-|t|)*v),
       Function.update (s-offset s z) i (t-(1-|t|)*v)) := by
  ext j <;> by_cases hj : j = i <;> simp [cubePair,offset,hj]

theorem pair_zero_left {t c : ℝ} (ht : |t| < 1) (hc : c ∈ Icc (0:ℝ) 1) :
    pairProb 0 c t = 0 := by
  rw [pairProb,pairTest_ordered ht le_rfl hc.1 hc.2]
  simp [testProb]

theorem pair_zero_right {t b : ℝ} (ht : |t| < 1) (hb : b ∈ Icc (0:ℝ) 1) :
    pairProb b 0 t = 0 := by
  rw [pairProb,pairTest_symm ht hb.2 zero_le_one]
  exact pair_zero_left ht hb

theorem tests_on_lines (hK : Inside K) (hT : Inside T) (i : Fin n) (x y : Space n)
    {t : ℝ} (ht : |t| < 1) :
    Face.marginal.real {v | t+(1-|t|)*v ∈ lineSet K i x ∧ t-(1-|t|)*v ∈ lineSet T i y} =
      pairProb (B K i x) (B T i y) t := by
  obtain ⟨hb,h⟩ := hK.shape i x
  obtain ⟨hc,k⟩ := hT.shape i y
  rcases h with ⟨h,h'⟩ | h
  · rw [h',pair_zero_left ht hc]
    simp [h]
  rcases k with ⟨k,k'⟩ | k
  · rw [k',pair_zero_right ht hb]
    simp [k]
  simp only [h,k,mem_Icc,pairProb,pairTest,abs_le]

theorem accept_update (hK : Inside K) (hT : Inside T) (i : Fin n) (s : Space n)
    {t : ℝ} (ht : |t| < 1) :
    accept K T (Function.update s i t) =
      ∫ z, pairProb (B K i (s+offset s z)) (B T i (s-offset s z)) t ∂Face.μ n := by
  let S := {z | cubePair (Function.update s i t,z) ∈ K ×ˢ T}
  have hS : MeasurableSet S :=
    (hK.body.compact.measurableSet.prod hT.body.compact.measurableSet).preimage (by fun_prop)
  let p := fun q : Space n × ℝ => Function.update q.1 i q.2
  have hp : MeasurePreserving p ((Face.μ n).prod Face.marginal) (Face.μ n) :=
    refresh_preserving i
  change (Face.μ n).real S = _
  rw [← preimage_real hp hS,← integral_section (hS.preimage hp.measurable)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← tests_on_lines hK hT i _ _ ht]
  congr 1
  ext v
  simp [S,p,cubePair_update,lineSet]

theorem pair_measurable {α : Type} [MeasurableSpace α] {b c t : α → ℝ}
    (hb : Measurable b) (hc : Measurable c) (ht : Measurable t) :
    Measurable fun p => pairProb (b p) (c p) (t p) := by
  let S : Set (α × ℝ) := {p | |t p.1 + (1-|t p.1|)*p.2| ≤ b p.1 ∧
    |t p.1 - (1-|t p.1|)*p.2| ≤ c p.1}
  have hS : MeasurableSet S := by
    exact (measurableSet_le (f := fun p : α × ℝ => |t p.1 + (1-|t p.1|)*p.2|)
      (by fun_prop) (hb.comp measurable_fst)).inter
        (measurableSet_le (f := fun p : α × ℝ => |t p.1 - (1-|t p.1|)*p.2|)
          (by fun_prop) (hc.comp measurable_fst))
  exact real_section hS

end Midpoint
