-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.AuxiliaryField
public import Midpoint.SignedParts
public import Midpoint.Envelope

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology
namespace Midpoint
variable {n : ℕ} (R : Rect n) {f q : Density n}

theorem Rect.div_integral (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin n) :
    (∫ x in R.region, along f i x) =
      ∫ x in R.region, (f (Function.update x i (R.hi i)) -
        f (Function.update x i (R.lo i))) / R.side i := by
  have hc := (along_smooth hf i).continuous
  rw [R.integral,← R.average i hc.measurable (R.integrable hc),R.integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [R.int_ν]
  have hd := along_line hf i x
  have hi := hc.comp (show Continuous (fun u => Function.update x i u) by fun_prop)
  exact congrArg (· / R.side i) (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hi.intervalIntegrable _ _))

theorem along_mul {g : Density n} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin n) (x : Space n) :
    along (fun y => f y * g y) i x = along f i x * g x + f x * along g i x := by
  have h := (along_line (hf.mul hg) i x (x i)).unique
    ((along_line hf i x (x i)).mul (along_line hg i x (x i)))
  simpa only [Function.update_eq_self] using h

def Rect.faceDensity (q : Density n) (i : Fin n) (v : ℝ) (x : Space n) :=
  R.diagEntry q i (Function.update x i v) / R.side i

theorem Rect.faceDensity_pos (hq : SmoothPositive q) (i : Fin n) (v : ℝ) (x : Space n) :
    0 < R.faceDensity q i v x := div_pos (R.diag_pos hq _ _) (R.side_pos i)

theorem Rect.faceDensity_smooth (hq : SmoothPositive q) (i : Fin n) (v : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (R.faceDensity q i v) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => Function.update x i v) := by
    apply contDiff_pi.mpr
    intro j
    by_cases h : j = i <;> simp [h] <;> fun_prop
  exact ((R.diag_smooth hq i).comp hu).div_const _

theorem Rect.faceDensity_mass (hq : SmoothPositive q) (i : Fin n) (v : ℝ) :
    (∫ x in R.region, R.faceDensity q i v x) = R.mass q := by
  have h (x : Space n) : R.marginal (R.faceDensity q i v) (i.val+1) x =
      R.marginal q i.val x := by
    have he (y : Space n) : Function.update (splice (i.val+1) x y) i v =
        splice (i.val+1) (Function.update x i v) y := by
      ext j
      by_cases hj : j = i <;> simp [splice,hj]
    rw [Rect.marginal]
    simp only [Rect.faceDensity,he]
    rw [integral_div]
    change R.marginal (R.diagEntry q i) (i.val+1) (Function.update x i v) / R.side i = _
    rw [R.diag_marginal hq,R.marginal_update q _ i le_rfl,mul_div_cancel_left₀ _ (R.side_pos i).ne']
  rw [Rect.mass,R.integral,R.integral,← R.marginal_mass (R.faceDensity_smooth hq i v)
    (i.val+1) i.isLt,funext h,R.marginal_mass hq.smooth i.val i.isLt.le]

def Rect.surface (q : Density n) (i : Fin n) (v : ℝ) : Measure (Space n) :=
  ((volume.restrict R.region).withDensity
    (fun x => ENNReal.ofReal (R.faceDensity q i v x))).map (fun x => Function.update x i v)

theorem Rect.surface_mass (hq : SmoothPositive q) (i : Fin n) (v : ℝ) :
    R.surface q i v univ = ENNReal.ofReal (R.mass q) := by
  have hm : Measurable (fun x : Space n => Function.update x i v) := by fun_prop
  have hi : IntegrableOn (R.faceDensity q i v) R.region :=
    (R.faceDensity_smooth hq i v).continuous.continuousOn.integrableOn_compact isCompact_Icc
  rw [Rect.surface,Measure.map_apply hm MeasurableSet.univ,preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (R.faceDensity_pos hq i v _).le),
    R.faceDensity_mass hq]

theorem Rect.surface_integral (hq : SmoothPositive q) (i : Fin n) (v : ℝ)
    {φ : Density n} (hφ : Continuous φ) :
    (∫ x, φ x ∂R.surface q i v) =
      ∫ x in R.region, R.faceDensity q i v x * φ (Function.update x i v) := by
  have hm : Measurable (fun x : Space n => Function.update x i v) := by fun_prop
  rw [Rect.surface,integral_map hm.aemeasurable hφ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (R.faceDensity_smooth hq i v).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (R.faceDensity_pos hq i v _).le,smul_eq_mul]

theorem Rect.surface_carried (q : Density n) (i : Fin n) (v : ℝ) :
    ∀ᵐ x ∂R.surface q i v, x i = v := by
  rw [Rect.surface]
  apply (ae_map_iff (by fun_prop) (measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const)).mpr
  exact ae_of_all _ fun _ => Function.update_self _ _ _

theorem Rect.surface_singular (q : Density n) (i : Fin n) (v : ℝ) (τ : Measure (Space n))
    (hτ : ∀ᵐ x ∂τ, x i ≠ v) : (R.surface q i v).MutuallySingular τ := by
  refine ⟨{x | x i = v}ᶜ, (measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const).compl,ae_iff.mp (R.surface_carried q i v),?_⟩
  rw [compl_compl]
  simpa using ae_iff.mp hτ

end Midpoint
