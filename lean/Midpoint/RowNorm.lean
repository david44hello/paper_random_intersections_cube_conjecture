-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BinomialBound
public import Midpoint.TwoStep

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {f g : ℝ → ℝ}

theorem UnitTest.L2 (hf : UnitTest f) {μ : Measure ℝ} [IsProbabilityMeasure μ] : MemLp f 2 μ :=
  MemLp.of_bound hf.meas.aestronglyMeasurable 1 (ae_of_all _ fun t => by simpa using hf.abs t)

theorem seg_center {m a : ℝ} (hf : MemLp f 2 seg) (hg : MemLp g 2 seg)
    (h : (∫ t, f t ∂seg) = m) :
    (∫ t, (f t - m)*(g t - a) ∂seg) =
      (∫ t, f t * g t ∂seg) - m * ∫ t, g t ∂seg := by
  have hi := hf.integrable one_le_two
  have hj := hg.integrable one_le_two
  have hk : Integrable (fun t => f t * g t) seg := hf.integrable_mul hg
  have he t : (f t-m)*(g t-a) = (f t*g t - m*g t) - (f t-m)*a := by ring
  simp_rw [he]
  rw [integral_sub (f := fun t => f t*g t - m*g t) (g := fun t => (f t-m)*a)
      (hk.sub (hj.const_mul _)) ((hi.sub (integrable_const _)).mul_const _),
    integral_sub hk (hj.const_mul _), integral_mul_const, integral_const_mul,
    integral_sub hi (integrable_const _), h,integral_const,probReal_univ,one_smul]
  ring

theorem row_normalized {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (∫ t, rowKernel x t ∂seg) = 1 := by
  have h : UnitTest (fun _ : ℝ => 1) := ⟨measurable_const,fun _ => le_rfl.trans zero_le_one,fun _ => le_rfl⟩
  simpa [twoStep,frontAvg,adjointAvg] using (twoStep_kernel h (fun _ => rfl) hx).symm

def avgSeg (f : ℝ → ℝ) := ∫ t, f t ∂seg
def segDeviation (f : ℝ → ℝ) := Real.sqrt (∫ t, (f t - avgSeg f)^2 ∂seg)

theorem segDeviation_sq (f : ℝ → ℝ) : segDeviation f ^ 2 = ∫ t, (f t-avgSeg f)^2 ∂seg :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem segDeviation_identity (hf : UnitTest f) :
    (avgSeg f)^2 + segDeviation f ^ 2 = ∫ t, f t^2 ∂seg := by
  rw [segDeviation_sq]
  simp_rw [sq]
  rw [seg_center (a := avgSeg f) hf.L2 hf.L2 (m := avgSeg f) rfl]
  unfold avgSeg
  ring

theorem twoStep_sup (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) :
    |twoStep f x - avgSeg f| ≤ 17/40 * segDeviation f := by
  obtain ⟨a,hi,ha⟩ := row_bound hx
  have hm : Measurable (fun t => rowKernel x t - a) := by unfold rowKernel; fun_prop
  have hk : MemLp (fun t => rowKernel x t-a) 2 seg :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  have hk' : MemLp (rowKernel x) 2 seg := by
    convert hk.add (memLp_const a) using 1
    ext t; simp
  have hj : MemLp (fun t => f t-avgSeg f) 2 seg := hf.L2.sub (memLp_const _)
  have h := seg_cs (f := fun t => f t-avgSeg f) (g := fun t => rowKernel x t-a)
    hj.integrable_sq hi (hj.integrable_mul hk)
  rw [seg_center hf.L2 hk' (m := avgSeg f) rfl,row_normalized hx,mul_one,← twoStep_kernel hf hs hx] at h
  apply le_of_sq_le_sq _ (by unfold segDeviation; positivity)
  rw [sq_abs,mul_pow,segDeviation_sq,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left ha (integral_nonneg fun _ => sq_nonneg _))

theorem scalar_mid_mass (hg : UnitTest g) :
    (∫ z, g (scalarMid z) ∂paired) = ∫ s, g s ∂triangular := by
  rw [paired,← transfer endpointPair_preserving
    (f := fun z => g (scalarMid z)) (hg.meas.comp (by unfold scalarMid; fun_prop))]
  have he (z : ℝ × ℝ) : scalarMid (endpointPair z) = z.1 := by simp [scalarMid,endpointPair]
  simp_rw [he]
  exact transfer measurePreserving_fst hg.meas

theorem front_mean (hf : UnitTest f) :
    (∫ s, frontAvg f s ∂triangular) = ∫ x, f x ∂Face.marginal := by
  have h := scalar_pairing hf (g := fun _ => 1) measurable_const
    (C := 1) (fun _ => by norm_num)
  simpa [adjointAvg] using h.symm

theorem twoStep_unit (hf : UnitTest f) : UnitTest (twoStep f) := adjoint_unit (front_unit hf)

theorem front_mass (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    pairMass (frontAvg f) = avgSeg f := by
  rw [← avg_pairMass (front_unit hf),scalar_mid_mass (front_unit hf),front_mean hf,
    even_integrate hf hs]
  rfl

theorem front_even_part (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    evenPart (frontAvg f) = twoStep f := by
  ext x
  change (twoStep f x + twoStep f (-x))/2 = twoStep f x
  rw [twoStep_even hf hs,add_self_div_two]

theorem twoStep_mean (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    avgSeg (twoStep f) = avgSeg f := by
  rw [← front_even_part hf hs]
  exact front_mass hf hs

theorem twoStep_energy (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    6 * (∫ x, (twoStep f x - avgSeg f)^2 ∂seg) ≤
      (∫ x, f x * twoStep f x ∂seg) - (avgSeg f)^2 := by
  have hg := front_unit hf
  have he := pair_energy hg
  have hq : UnitTest (fun s => frontAvg f s ^ 2) := by simpa [sq] using hg.mul hg
  have hp := scalar_pairing hf hg.meas hg.abs
  have hfs : ∀ t, f (-t)*twoStep f (-t) = f t*twoStep f t := fun t => by rw [hs,twoStep_even hf hs]
  change (∫ x, f x * twoStep f x ∂Face.marginal) = ∫ s, frontAvg f s * frontAvg f s ∂triangular at hp
  rw [even_integrate (hf.mul (twoStep_unit hf)) hfs] at hp
  simp_rw [← sq] at hp
  rw [scalar_mid_mass hq,← hp,front_mass hf hs] at he
  have hv := (even_control hg).gap
  unfold centeredPart at hv
  rw [front_even_part hf hs, front_mass hf hs, Real.sq_sqrt (energySeg_nonneg _)] at hv
  linarith only [hv,he,energySeg_nonneg (slopeOdd (frontAvg f))]

theorem twoStep_gap (hf : UnitTest f) (hs : ∀ t, f (-t) = f t) :
    (∫ x, (twoStep f x - avgSeg f)^2 ∂seg) ≤ segDeviation f ^ 2 / 36 := by
  have hg := twoStep_unit hf
  let m := avgSeg f
  have hi : MemLp (fun t => f t-m) 2 seg := hf.L2.sub (memLp_const _)
  have hj : MemLp (fun t => twoStep f t-m) 2 seg := hg.L2.sub (memLp_const _)
  have hc := seg_cs (f := fun t => f t-m) (g := fun t => twoStep f t-m)
    hi.integrable_sq hj.integrable_sq (hi.integrable_mul hj)
  rw [seg_center hf.L2 hg.L2 (m := m) rfl,
    show (∫ t, twoStep f t ∂seg) = m from twoStep_mean hf hs,← sq] at hc
  let v := ∫ x, (twoStep f x-m)^2 ∂seg
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have h := pow_le_pow_left₀ (show 0 ≤ 6*v by positivity) (twoStep_energy hf hs) 2
  rw [segDeviation_sq]
  rcases hv.eq_or_lt with hz|hp
  · change v ≤ _
    rw [← hz]
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  apply (mul_le_mul_iff_left₀ hp).mp
  have hh := h.trans hc
  unfold v m at *
  linarith only [hh]

end Midpoint
