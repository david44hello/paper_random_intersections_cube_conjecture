-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Flux
public import Midpoint.ColumnBound

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ} (R : Rect n) {p q : Density n}

theorem Rect.face_identity (hq : SmoothPositive q) (i : Fin n)
    {φ : Density n} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (∫ x in R.region, ∑ j, R.entry q i j x * along φ j x) =
      (∫ x, φ x ∂R.surface q i (R.hi i)) - ∫ x, φ x ∂R.surface q i (R.lo i) := by
  let f := fun j x => R.entry q i j x * φ x
  have hf (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (f j) := (R.entry_smooth hq i j).mul hφ
  have he : (fun x => ∑ j, R.entry q i j x * along φ j x) =
      fun x => ∑ j, along (f j) j x := by
    ext x
    unfold f
    simp_rw [along_mul (R.entry_smooth hq i _) hφ]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,R.div_zero hq,zero_mul,zero_add]
  have hi (j : Fin n) : IntegrableOn (along (f j) j) R.region :=
    (along_smooth (hf j) j).continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [he,integral_finsetSum _ (fun j _ => hi j),Finset.sum_eq_single i]
  · have hj (v : ℝ) : IntegrableOn
        (fun x => R.faceDensity q i v x * φ (Function.update x i v)) R.region :=
      ((R.faceDensity_smooth hq i v).continuous.mul
        (hφ.continuous.comp (by fun_prop))).continuousOn.integrableOn_compact isCompact_Icc
    rw [R.div_integral (hf i),R.surface_integral hq i _ hφ.continuous,
      R.surface_integral hq i _ hφ.continuous,← integral_sub (hj _) (hj _)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [f,Rect.faceDensity]
    rw [R.entry_diag]
    ring
  · intro j _ hj
    rw [R.div_integral (hf j)]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    dsimp only [f]
    rw [R.entry_boundary hq hj _ (Or.inr (Function.update_self _ _ _)),
        R.entry_boundary hq hj _ (Or.inl (Function.update_self _ _ _))]
    simp
  · simp

theorem Rect.signed_surface (hp : Carried R p) (hq : SmoothPositive q) (i : Fin n) :
    ∃ σ : SignedMeasure (Space n), σ.totalVariation.MutuallySingular (law p) ∧
      σ.totalVariation.real univ = 2 * R.mass q ∧
      ∀ φ : Density n, ContDiff ℝ (⊤ : ℕ∞) φ →
        (∫ x in R.region, ∑ j, R.entry q i j x * along φ j x) = signedPair σ φ := by
  have hi (v : ℝ) : IsFiniteMeasure (R.surface q i v) :=
    ⟨by rw [R.surface_mass hq]; exact ENNReal.ofReal_lt_top⟩
  have h₁ := R.surface_singular q i (R.hi i) (R.surface q i (R.lo i))
    ((R.surface_carried q i (R.lo i)).mono fun _ hx => hx.trans_ne (R.lt i).ne)
  have h₂ := R.surface_singular q i (R.hi i) (law p)
    (hp.ae_interior.mono fun _ hx => (Rect.interior_coord hx i).2.ne)
  have h₃ := R.surface_singular q i (R.lo i) (law p)
    (hp.ae_interior.mono fun _ hx => (Rect.interior_coord hx i).1.ne')
  obtain ⟨σ,hs,hm,he⟩ := signed_parts _ _ _ h₁ h₂ h₃
  refine ⟨σ,hs,?_,fun φ hφ => (R.face_identity hq i hφ).trans (he φ).symm⟩
  rw [hm,Measure.real,Measure.real,R.surface_mass hq,R.surface_mass hq,
    ENNReal.toReal_ofReal (R.mass_pos hq).le,two_mul]

def Rect.Hfield (q : Density n) (x : Space n) : Mat n :=
  Matrix.of fun j i => R.region.indicator (R.entry q i j) x

theorem Rect.witness (hp : Carried R p) (hq : SmoothPositive q) :
    ∃ F : Field n, Admissible p R.region F ∧ F.H = R.Hfield q ∧
      ∀ i, columnCost p F i = Real.sqrt 12 * R.mass q := by
  choose σ hs hm he using R.signed_surface hp hq
  let F : Field n := ⟨R.Hfield q,fun _ _ => 0,σ⟩
  have := hp.prob
  have hR : MeasurableSet R.region := measurableSet_Icc
  refine ⟨F,⟨?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · intro j i
    exact (integrable_indicator_iff hR).mpr ((R.entry_smooth hq i j).continuous.continuousOn.integrableOn_compact
      isCompact_Icc)
  · intro x hx
    ext j i
    exact indicator_of_notMem hx _
  · filter_upwards with x
    intro j i h
    change R.region.indicator (R.entry q i j) x = 0
    simp [Rect.entry,h]
  · filter_upwards with x
    intro i
    change 0 ≤ R.region.indicator (R.entry q i i) x
    rw [R.entry_diag]
    exact indicator_nonneg (fun _ _ => (R.diag_pos hq _ _).le) _
  · filter_upwards [hp.ae_mem] with x hx
    intro i
    change 0 < R.region.indicator (R.entry q i i) x
    rw [indicator_of_mem hx,R.entry_diag]
    exact R.diag_pos hq _ _
  · intro i
    refine ⟨integrable_const _,hs i,?_⟩
    intro φ hφ _
    have h : (fun x => ∑ j, F.H x j i * fderiv ℝ φ x (Pi.single j 1)) =
        R.region.indicator (fun x => ∑ j, R.entry q i j x * along φ j x) := by
      ext x
      by_cases hx : x ∈ R.region <;> simp [F,Rect.Hfield,hx,along]
    rw [h,integral_indicator hR, he i φ hφ]
    simp [F]
  · intro i
    simp [columnCost,F,hm i,sqrt_twelve,mul_assoc]

end Midpoint
