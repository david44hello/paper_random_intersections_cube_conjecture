-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Line
public import Midpoint.Support.CubeLocal.Proofs.UniformBody
public import Midpoint.Support.CubeLocal.Proofs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open scoped NNReal

variable {m n : ℕ} {δ : ℝ} {f : Density m} {k : ℝ≥0}

/-- Expectation on the free coordinates of a single face. -/
def E (f : Density m) : ℝ := (∫ z in cube m, f z) / vol (cube m)

def D (z : Space m) : ℝ := 3 * sqNorm z - m

def L (f : Density m) : ℝ := E (fun z => D z * f z)

def energy (f : Density m) (i : Fin m) (z : Space m) : ℝ :=
  ((1 - z i ^ 2) * lineDeriv ℝ f z (Pi.single i 1)) ^ 2

def gradSq (f : Density m) (z : Space m) : ℝ := ∑ i, energy f i z

theorem energy_integrable (hf : LipschitzWith k f) (i : Fin m) :
    IntegrableOn (energy f i) (cube m) := by
  let v : Space m := Pi.single i 1
  have hd : Measurable (fun z => lineDeriv ℝ f z v) := measurable_lineDeriv hf.continuous
  have hi : IntegrableOn (fun z => (lineDeriv ℝ f z v)^2) (cube m) := by
    refine (integrableOn_const (C := ((k:ℝ) * ‖v‖)^2) (cube_body m).compact.measure_lt_top.ne).mono'
      (hd.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_lineDeriv_le_of_lipschitz ℝ hf) _
  unfold energy
  simp only [mul_pow]
  exact hi.continuousOn_mul (by fun_prop) (cube_body m).compact

theorem gradSq_integrable (hf : LipschitzWith k f) :
    IntegrableOn (gradSq f) (cube m) :=
  integrable_finsetSum _ (fun i _ => energy_integrable hf i)

theorem continuous_D : Continuous (D (m := m)) := by
  unfold D sqNorm
  fun_prop

theorem E_const (r : ℝ) : E (m := m) (fun _ => r) = r := by
  rw [E, setIntegral_const, smul_eq_mul]
  change vol (cube m) * r / vol (cube m) = _
  have hv := (cube_body m).vol_pos
  field_simp

theorem E_mul (r : ℝ) (f : Density m) : E (fun x => r * f x) = r * E f := by
  rw [E, E, integral_const_mul, mul_div_assoc]

theorem E_sub {g : Density m} (hf : IntegrableOn f (cube m)) (hg : IntegrableOn g (cube m)) :
    E (fun z => f z - g z) = E f - E g := by
  rw [E, E, E, integral_sub hf hg, sub_div]

theorem E_mono {g : Density m} (hf : IntegrableOn f (cube m)) (hg : IntegrableOn g (cube m))
    (hle : ∀ z ∈ cube m, f z ≤ g z) : E f ≤ E g :=
  div_le_div_of_nonneg_right (setIntegral_mono_on hf hg (cube_body m).compact.measurableSet hle)
    (cube_body m).vol_pos.le

theorem continuousOn_H (h : Small n δ) (hf : Continuous f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) (j : ℕ) :
    ContinuousOn (fun z => H j (f z)) (cube m) := by
  by_cases hj : j = 0
  · simp [hj, H, continuousOn_const]
  intro z hz
  exact (hasDerivAt_H (Nat.pos_of_ne_zero hj) (h.base_pos (hb z hz))).continuousAt.comp_continuousWithinAt
    hf.continuousWithinAt

/-- Coordinate Fubini formula using the order of the remaining coordinates
induced by deleting i. -/
theorem integrate_coordinate (i : Fin (m+1)) {g : Density (m+1)}
    (hg : IntegrableOn g (cube (m+1))) :
    (∫ x in cube (m+1), g x) =
      ∫ z in cube m, ∫ t in (-1:ℝ)..1, g (i.insertNth t z) := by
  let e : ℝ × Space m ≃ᵐ Space (m+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm _
  have heπ : e ⁻¹' (cube (m+1)) = Icc (-1:ℝ) 1 ×ˢ cube m :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  rw [← hem.integrableOn_comp_preimage e.measurableEmbedding, heπ, Measure.volume_eq_prod,
    IntegrableOn, ← Measure.prod_restrict] at hg
  rw [← hem.map_eq, setIntegral_map_equiv, heπ, Measure.volume_eq_prod,
    ← Measure.prod_restrict, integral_prod_symm (fun x => g (e x)) hg]
  refine setIntegral_congr_fun (cube_body m).compact.measurableSet fun z _ => ?_
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  rfl

theorem insert_mem_cube (i : Fin (m+1)) {z : Space m} (hz : z ∈ cube m)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) : i.insertNth t z ∈ cube (m+1) := by
  constructor <;> intro j <;> refine i.succAboveCases ?_ (fun l => ?_) j
  · simpa using ht.1
  · simpa using hz.1 l
  · simpa using ht.2
  · simpa using hz.2 l

theorem insert_shift (i : Fin (m+1)) (z : Space m) (x t : ℝ) :
    (i.insertNth x z : Space (m+1)) + t • Pi.single i 1 = i.insertNth (x+t) z := by
  ext j
  refine i.succAboveCases ?_ (fun l => ?_) j
  · simp
  · simp

theorem lineDeriv_insert (i : Fin (m+1)) (z : Space m) (x : ℝ) (g : Density (m+1)) :
    lineDeriv ℝ g (i.insertNth x z) (Pi.single i 1) =
      deriv (fun t => g (i.insertNth t z)) x := by
  unfold lineDeriv
  simp_rw [insert_shift]
  simpa only [add_zero] using deriv_comp_const_add (fun t => g (i.insertNth t z)) x 0

theorem coordinate_comparison (h : Small n δ) (hc : ConvexOn ℝ univ f)
    (hf : LipschitzWith k f) (hb : ∀ z ∈ cube m, |f z| ≤ δ) (i : Fin m) :
    0 ≤ ∫ z in cube m, 4 * (3*(z i)^2-1) * (H (n+2) (f z) - (1-(n+3:ℝ)*δ)*f z) +
      (2*((n:ℝ)+3)) * energy f i z := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ l =>
    rw [integrate_coordinate i]
    · apply setIntegral_nonneg (cube_body l).compact.measurableSet
      intro z hz
      let r : ℝ → Space (l+1) := fun t => i.insertNth t z
      have hc' : ConvexOn ℝ univ (fun t => f (r t)) := by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        have he : r (a • x + b • y) = a • r x + b • r y := by
          ext j
          refine i.succAboveCases ?_ (fun s => ?_) j
          · simp [r]
          · simp [r, ← add_mul, hab]
        dsimp only
        rw [he]
        exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
      have hr : ContDiff ℝ 1 r := by
        have he : r = fun t => (i.insertNth 0 z : Space (l+1)) + t • Pi.single i 1 :=
          funext fun t => by rw [insert_shift, zero_add]
        rw [he]
        fun_prop
      have hac := hf.comp_absolutelyContinuousOnInterval
        (hr.contDiffOn.absolutelyContinuousOnInterval (a := -1) (b := 1))
      simp only [energy, Fin.insertNth_apply_same, lineDeriv_insert]
      exact line_comparison h hc' hac (fun t ht => hb _ (insert_mem_cube i hz ht))
    · apply Integrable.add
      · have hH := continuousOn_H h hf.continuous hb (n+2)
        apply ContinuousOn.integrableOn_compact (cube_body _).compact
        exact ContinuousOn.mul (by fun_prop) (hH.sub (continuousOn_const.mul hf.continuous.continuousOn))
      · exact (energy_integrable hf i).const_mul _

/-- The inequality immediately before (facegap), obtained by summing
the nonsmooth one-dimensional estimates over the free coordinates. -/
theorem chain_lower (h : Small n δ) (hc : ConvexOn ℝ univ f) (hf : LipschitzWith k f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) :
    (1-((n:ℝ)+3)*δ) * L f - ((n:ℝ)+3)/2 * E (gradSq f) ≤
      L (fun z => H (n+2) (f z)) := by
  let b := 1-((n:ℝ)+3)*δ
  let g := fun z => H (n+2) (f z)
  let G := fun i : Fin m => fun z : Space m =>
    4 * (3*(z i)^2 - 1) * (g z - b*f z) + 2*((n:ℝ)+3) * energy f i z
  have hg : ContinuousOn g (cube m) := continuousOn_H h hf.continuous hb _
  have hi (i : Fin m) : IntegrableOn (G i) (cube m) := by
    apply Integrable.add
    · apply ContinuousOn.integrableOn_compact (cube_body _).compact
      exact ContinuousOn.mul (by fun_prop) (hg.sub (continuousOn_const.mul hf.continuous.continuousOn))
    · exact (energy_integrable hf i).const_mul _
  have he (z : Space m) : ∑ i, G i z =
      4 * (D z * g z) - (4*b)*(D z*f z) + 2*((n:ℝ)+3) * gradSq f z := by
    simp only [G, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, D, sqNorm, gradSq]
    ring
  have hsum : 0 ≤ ∫ z in cube m, ∑ i, G i z := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_nonneg fun i _ => coordinate_comparison h hc hf hb i
  have hig := ((continuous_D.continuousOn.mul hg).integrableOn_compact
    (μ := volume) (cube_body _).compact).const_mul 4
  have hif := ((continuous_D.mul hf.continuous).continuousOn.integrableOn_compact
    (μ := volume) (cube_body _).compact).const_mul (4*b)
  simp_rw [he] at hsum
  simp only [Pi.mul_apply] at hig hif
  erw [integral_add (hig.sub hif) ((gradSq_integrable hf).const_mul _),
    integral_sub hig hif, integral_const_mul, integral_const_mul, integral_const_mul] at hsum
  change b * L f - _ ≤ L g
  unfold L E
  have hv := (cube_body m).vol_pos
  field_simp
  linarith only [hsum]

end RadialGap
end CubeLocal
