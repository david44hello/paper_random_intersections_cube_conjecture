-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.BadPair

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {δ ε κ a m : ℝ}

def leftB (K : Set (Space n)) (i : Fin n) (s z : Space n) := B K i (s+offset s z)
def rightB (K : Set (Space n)) (i : Fin n) (s z : Space n) := B K i (s-offset s z)
def lineAt (K : Set (Space n)) (i : Fin n) (s : Space n) (t : ℝ) :=
  lineRate K i (Function.update s i t)

theorem section_mix (hK : Inside K) (i : Fin n) (s : Space n) :
    MixLaw (Face.μ n) (leftB K i s) (rightB K i s) (lineAt K i s) := by
  have hb := B_unit hK i
  refine ⟨hb.comp (show Measurable (fun z => s+offset s z) by unfold offset; fun_prop),
    hb.comp (show Measurable (fun z => s-offset s z) by unfold offset; fun_prop),?_,?_⟩
  · exact (lineRate_test hK.body i).comp
      (p := fun p : ℝ × Space n => (Function.update s i p.1,p.2)) (by fun_prop)
  exact (Face.ae_cube n).mono fun z hz t ht => lineRate_section hK i s hz ht

theorem base_reflect (hK : Inside K) (i : Fin n) (s : Space n) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ z, g (rightB K i s z) ∂Face.μ n) = ∫ z, g (leftB K i s z) ∂Face.μ n := by
  have he (z : Space n) : leftB K i s (-z) = rightB K i s z := by
    have h : offset s (-z) = -offset s z := by ext; simp [offset]
    rw [leftB,rightB,h,sub_eq_add_neg]
  simp_rw [← he]
  exact transfer (cube_reflect n) (f := fun z => g (leftB K i s z))
    (hg.comp (section_mix hK i s).left.meas)

theorem base_reliable (hK : Inside K) (i : Fin n) {s : Space n}
    (hs : s ∉ badMidpoints (B K i) κ) :
    Reliable (Face.μ n) (leftB K i s) (rightB K i s) κ := by
  have h : rawLoss (Face.μ n) (leftB K i s) ≤ κ := le_of_not_gt hs
  refine ⟨h,?_⟩
  unfold rawLoss
  rw [base_reflect hK i s (g := fun x => 1-x) (by fun_prop)]
  exact h

theorem mixPivot_at (hK : Body K) (i : Fin n) (s : Space n) (t : ℝ) :
    mixPivot (Face.μ n) (lineAt K i s) t = pivotGainAt K i (Function.update s i t) := by
  have he : mixMean (Face.μ n) (lineAt K i s) t = R₂ K (Function.update s i t) :=
    lineRate_mean hK i _
  rw [mixPivot,mixRatio,he,pivotGainAt,fiberPivot,pivotLog,insideFiber_mass]
  rfl

theorem mixInfo_at (hK : Inside K) (i : Fin n) (s : Space n) :
    mixInfo (Face.μ n) (lineAt K i s) (fun z => leftB K i s z * rightB K i s z) =
      (∫ t, rateLog K i (Function.update s i t) ∂triangular) -
      (∫ t, mulLog (R₂ K (Function.update s i t)) ∂triangular) +
      mulLog (lineMean (R₂ K) i s) - productLog K i s := by
  have h := section_mix hK i s
  have he (t) : mixMean (Face.μ n) (lineAt K i s) t = R₂ K (Function.update s i t) :=
    lineRate_mean hK.body i _
  rw [mixInfo,← mix_total h.test h.average]
  simp_rw [he]
  rfl

def Expected {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (m : ℝ) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = m

section
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {u v : ℝ}

theorem Expected.add (h : Expected μ f u) (j : Expected μ g v) :
    Expected μ (fun x => f x+g x) (u+v) := ⟨h.1.add j.1,by rw [integral_add h.1 j.1,h.2,j.2]⟩

theorem Expected.sub (h : Expected μ f u) (j : Expected μ g v) :
    Expected μ (fun x => f x-g x) (u-v) := ⟨h.1.sub j.1,by rw [integral_sub h.1 j.1,h.2,j.2]⟩

theorem Expected.scale (h : Expected μ f u) (c : ℝ) :
    Expected μ (fun x => c*f x) (c*u) := ⟨h.1.const_mul c, by rw [integral_const_mul,h.2]⟩

theorem Expected.prod {β : Type} [MeasurableSpace β] {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {k : β → ℝ}
    (h : Expected μ f u) (j : Expected ν k v) :
    Expected (μ.prod ν) (fun p => f p.1 * k p.2) (u*v) :=
  ⟨h.1.mul_prod j.1, by rw [integral_prod_mul,h.2,j.2]⟩

theorem BTest.expect [IsProbabilityMeasure μ] (h : BTest f) :
    Expected μ f (∫ x, f x ∂μ) := ⟨h.int,rfl⟩

end

theorem lineMean_expected {g : Density n} (i : Fin n) (hm : Measurable g)
    (hi : Integrable g (centers n)) :
    Expected (centers n) (lineMean g i) (∫ s, g s ∂centers n) :=
  ⟨(((refresh_preserving (μ := triangular) i).integrable_comp hm.aestronglyMeasurable).mpr
    hi).integral_prod_left,refresh_integral i hm hi⟩

theorem mixInfo_expected (hK : Inside K) (i : Fin n) :
    Expected (centers n) (fun s =>
      mixInfo (Face.μ n) (lineAt K i s) (fun z => leftB K i s z * rightB K i s z))
      (infoGain K i) := by
  have hr := R₂_unit hK.body
  have ha := log_section (lineRate_test hK.body i)
  have hb := log_section (pairLengths_test hK i)
  have h₁ := lineMean_expected (g := rateLog K i) i ha.1 ha.2
  have h₂ := lineMean_expected (g := fun s => mulLog (R₂ K s)) i
    (mulLog_cont.measurable.comp hr.meas) hr.log_int
  have h₃ : Expected (centers n) (fun s => mulLog (lineMean (R₂ K) i s))
      (logMoment (lineMean (R₂ K) i) 0) :=
    ⟨(lineMean_unit hr i).log_int,by simp [logMoment]⟩
  have h₄ : Expected (centers n) (productLog K i) (∫ s, productLog K i s ∂centers n) := ⟨hb.2,rfl⟩
  have he := ((h₁.sub h₂).add h₃).sub h₄
  simp_rw [mixInfo_at hK]
  simpa only [infoGain,logMoment,add_zero,lineMean] using he

def actualGain (K : Set (Space n)) (i : Fin n) (s : Space n) :=
  totalGain (Face.μ n) (lineAt K i s) (leftB K i s) (rightB K i s)

theorem actualGain_expected (hK : Inside K) (i : Fin n) :
    Expected (centers n) (actualGain K i) (varianceGain K i + 2*infoGain K i) := by
  obtain ⟨hi,he⟩ := pivotGainAt_int hK.body i
  have h : Expected (centers n) (fun s => ∫ t, mixPivot (Face.μ n) (lineAt K i s) t ∂triangular)
      (varianceGain K i) := by
    simp_rw [mixPivot_at hK.body,← he]
    exact lineMean_expected i (pivotGainAt_meas hK.body i) hi
  exact h.add ((mixInfo_expected hK i).scale 2)

end Midpoint
