-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PartMoments
public import Midpoint.MovingMean
public import Midpoint.EvenPoint
public import Midpoint.OddGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

def slopePlus (g : ℝ → ℝ) (t : ℝ) := (g ((1+t)/2) - g (-((1-t)/2)))/2
def reflected (g : ℝ → ℝ) (x : ℝ) := g (-x)
def slopeEven (g : ℝ → ℝ) (t : ℝ) := (slopePlus g t + slopePlus (reflected g) t)/2
def slopeOdd (g : ℝ → ℝ) (t : ℝ) := (slopePlus g t - slopePlus (reflected g) t)/2

def evenPart (g : ℝ → ℝ) (x : ℝ) := (adjointAvg g x + adjointAvg g (-x))/2
def oddPart (g : ℝ → ℝ) (x : ℝ) := (adjointAvg g x - adjointAvg g (-x))/2
def pairMass (g : ℝ → ℝ) := ∫ x, evenPart g x ∂seg
def centeredPart (g : ℝ → ℝ) (x : ℝ) := evenPart g x - pairMass g

def energySeg (d : ℝ → ℝ) := ∫ t, (1-t^2)*d t^2 ∂seg

variable {g : ℝ → ℝ}

theorem flip_unit (hg : UnitTest g) : UnitTest (reflected g) := hg.comp measurable_neg

theorem evenPart_unit (hg : UnitTest g) : UnitTest (evenPart g) := by
  have hh := adjoint_unit hg
  refine ⟨(hh.meas.add (hh.meas.comp measurable_neg)).div_const _, ?_, ?_⟩
  · intro x; unfold evenPart; linarith [hh.lo x,hh.lo (-x)]
  intro x; unfold evenPart; linarith [hh.hi x,hh.hi (-x)]

theorem pairMass_bounds (hg : UnitTest g) : 0 ≤ pairMass g ∧ pairMass g ≤ 1 := by
  have he := evenPart_unit hg
  refine ⟨integral_nonneg he.lo,?_⟩
  simpa [pairMass] using integral_mono (he.int (μ := seg)) (integrable_const 1) he.hi

theorem centered_bdd (hg : UnitTest g) : BddOne (centeredPart g) := by
  have he := evenPart_unit hg
  refine ⟨he.meas.sub_const _,fun x => abs_le.mpr ?_⟩
  obtain ⟨hm,hm'⟩ := pairMass_bounds hg
  unfold centeredPart
  constructor <;> linarith [he.lo x,he.hi x]

theorem odd_bdd (hg : UnitTest g) : BddOne (oddPart g) := by
  have hh := adjoint_unit hg
  refine ⟨(hh.meas.sub (hh.meas.comp measurable_neg)).div_const _,fun x => abs_le.mpr ?_⟩
  unfold oddPart
  constructor <;> linarith [hh.lo x,hh.lo (-x),hh.hi x,hh.hi (-x)]

theorem slope_plus_bdd (hg : UnitTest g) : BddOne (slopePlus g) := by
  have hm := hg.meas
  refine ⟨by unfold slopePlus; fun_prop,fun t => abs_le.mpr ?_⟩
  unfold slopePlus
  constructor <;> linarith [hg.lo ((1+t)/2),hg.hi ((1+t)/2),
    hg.lo (-((1-t)/2)),hg.hi (-((1-t)/2))]

theorem slope_even_bdd (hg : UnitTest g) : BddOne (slopeEven g) := by
  have h := slope_plus_bdd hg
  have k := slope_plus_bdd (flip_unit hg)
  refine ⟨(h.meas.add k.meas).div_const _,fun t => abs_le.mpr ?_⟩
  unfold slopeEven
  constructor <;> linarith [abs_le.mp (h.bound t), abs_le.mp (k.bound t)]

theorem slope_odd_bdd (hg : UnitTest g) : BddOne (slopeOdd g) := by
  have h := slope_plus_bdd hg
  have k := slope_plus_bdd (flip_unit hg)
  refine ⟨(h.meas.sub k.meas).div_const _,fun t => abs_le.mpr ?_⟩
  unfold slopeOdd
  constructor <;> linarith [abs_le.mp (h.bound t), abs_le.mp (k.bound t)]

theorem adjoint_window (g : ℝ → ℝ) (x : ℝ) : adjointAvg g x = windowAvg g x := by
  rw [adjointAvg,Face.marginal,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,smul_eq_mul]
  rfl

theorem adjoint_flip (hg : UnitTest g) (x : ℝ) :
    adjointAvg g (-x) = adjointAvg (reflected g) x := by
  unfold adjointAvg reflected
  rw [← transfer (f := fun y => g ((-x+y)/2)) reflect_marginal
    (hg.meas.comp (by fun_prop : Measurable (fun y : ℝ => (-x+y)/2)))]
  simp_rw [show ∀ y : ℝ, (-x + -y)/2 = -((x+y)/2) by intro; ring]

theorem slope_integrals (hg : UnitTest g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    evenPart g x = adjointAvg g 0 + primSeg (slopeEven g) x ∧
    oddPart g x = primSeg (slopeOdd g) x := by
  have hp : adjointAvg g x = adjointAvg g 0 + primSeg (slopePlus g) x := by
    rw [adjoint_window,adjoint_window]
    exact window_shift hg.meas hg.abs hx.1 hx.2
  have hr := flip_unit hg
  have hn : adjointAvg g (-x) = adjointAvg g 0 + primSeg (slopePlus (reflected g)) x := by
    have hz := adjoint_flip hg 0
    rw [neg_zero] at hz
    rw [adjoint_flip hg,hz,adjoint_window,adjoint_window]
    exact window_shift hr.meas hr.abs hx.1 hx.2
  have hi : IntegrableOn (slopePlus g) (Icc 0 x) :=
    (show IntegrableOn (slopePlus g) (Icc 0 1) volume from (slope_plus_bdd hg).int).mono_set
      (Icc_subset_Icc_right hx.2)
  have hj : IntegrableOn (slopePlus (reflected g)) (Icc 0 x) :=
    (show IntegrableOn (slopePlus (reflected g)) (Icc 0 1) volume from (slope_plus_bdd hr).int).mono_set
      (Icc_subset_Icc_right hx.2)
  rw [evenPart,oddPart,hp,hn]
  unfold primSeg slopeEven slopeOdd
  rw [integral_div,integral_add hi hj,integral_div,integral_sub hi hj]
  constructor <;> ring

theorem pairMass_formula (hg : UnitTest g) :
    pairMass g = adjointAvg g 0 + ∫ t, (1-t)*slopeEven g t ∂seg := by
  have he := slope_even_bdd hg
  have h : primSeg (slopeEven g) =ᵐ[seg] fun x => evenPart g x - adjointAvg g 0 :=
    seg_ae.mono fun x hx => by
      change primSeg (slopeEven g) x = evenPart g x - adjointAvg g 0
      rw [(slope_integrals hg hx).1]
      ring
  rw [← primSeg_mean he.meas he.bound,integral_congr_ae h,
    integral_sub (evenPart_unit hg).int (integrable_const _),integral_const, probReal_univ,
    one_smul,pairMass]
  ring

theorem energySeg_nonneg (d : ℝ → ℝ) : 0 ≤ energySeg d := by
  apply integral_nonneg_of_ae
  filter_upwards [seg_ae] with t ht
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) (sq_nonneg _)

theorem odd_control (hg : UnitTest g) :
    OddControl (oddPart g) (Real.sqrt (energySeg (slopeOdd g))) := by
  have ho := slope_odd_bdd hg
  refine ⟨odd_bdd hg,Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sq_sqrt (energySeg_nonneg _)]
    exact (integral_congr_ae (seg_ae.mono (fun x hx =>
      congrArg (fun v => v^2) (slope_integrals hg hx).2))).trans_le (odd_gap ho.meas ho.bound)
  · filter_upwards [seg_ae_open] with x hx
    rw [(slope_integrals hg (Ioo_subset_Icc_self hx)).2,Real.sq_sqrt (energySeg_nonneg _)]
    exact odd_point ho.meas ho.bound hx.1.le hx.2

theorem odd_vanish (hg : UnitTest g) (he : ∀ t, g (-t) = g t) (x) : oddPart g x = 0 := by
  have hf : reflected g = g := funext he
  rw [oddPart,adjoint_flip hg,hf,sub_self,zero_div]

end Midpoint
