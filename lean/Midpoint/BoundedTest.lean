-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.MixtureLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f g : α → ℝ}

/-- Bounded measurable tests, including signed and unnormalized weights. -/
structure BTest (f : α → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ x, |f x| ≤ C

theorem UnitTest.bdd (h : UnitTest f) : BTest f := ⟨h.meas,1,h.abs⟩

theorem BTest.int (h : BTest f) : Integrable f μ := by
  obtain ⟨C,b⟩ := h.bdd; exact bound_int h.meas b

theorem BTest.comp (h : BTest f) {p : β → α} (hp : Measurable p) :
    BTest (fun x => f (p x)) := by
  obtain ⟨C,b⟩ := h.bdd
  exact ⟨h.meas.comp hp,C,fun _ => b _⟩

theorem BTest.add (h : BTest f) (k : BTest g) : BTest (fun x => f x + g x) := by
  obtain ⟨C,b⟩ := h.bdd
  obtain ⟨D,d⟩ := k.bdd
  exact ⟨h.meas.add k.meas,C+D,fun x => (abs_add_le _ _).trans (add_le_add (b x) (d x))⟩

theorem BTest.sub (h : BTest f) (k : BTest g) : BTest (fun x => f x - g x) := by
  obtain ⟨C,b⟩ := h.bdd
  obtain ⟨D,d⟩ := k.bdd
  exact ⟨h.meas.sub k.meas,C+D,fun x => (abs_sub _ _).trans (add_le_add (b x) (d x))⟩

theorem BTest.mul (h : BTest f) (k : BTest g) : BTest (fun x => f x * g x) := by
  obtain ⟨C,b⟩ := h.bdd
  obtain ⟨D,d⟩ := k.bdd
  exact ⟨h.meas.mul k.meas,C*D,fun x => by
    rw [abs_mul]; exact mul_le_mul (b x) (d x) (abs_nonneg _) ((abs_nonneg _).trans (b x))⟩

theorem BTest.const (c : ℝ) : BTest (fun _ : α => c) :=
  ⟨measurable_const,|c|,fun _ => le_rfl⟩

theorem BTest.scale (h : BTest f) (c : ℝ) : BTest (fun x => c*f x) := (BTest.const c).mul h

theorem BTest.sq (h : BTest f) : BTest (fun x => f x^2) := by
  simpa only [_root_.sq] using h.mul h

theorem BTest.mask (h : BTest f) {S : Set α} (hs : MeasurableSet S) : BTest (S.indicator f) := by
  obtain ⟨C,b⟩ := h.bdd
  refine ⟨h.meas.indicator hs,C,fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]; exact b x
  rw [indicator_of_notMem hx,abs_zero]; exact (abs_nonneg _).trans (b x)

theorem BTest.avg {F : β × α → ℝ} (h : BTest F) (μ : Measure α) [IsProbabilityMeasure μ] :
    BTest (fun y => ∫ z, F (y,z) ∂μ) := by
  obtain ⟨C,b⟩ := h.bdd
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,C,fun y => ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => F (y,z)) (C := C)
    (ae_of_all _ fun z => by simpa using b (y,z))

def nearMark (δ b : ℝ) := if 1-δ ≤ b then (1:ℝ) else 0
def tinyMark (δ b : ℝ) := if 0 < b ∧ b < 1-δ then (1:ℝ) else 0

theorem nearMark_unit (hf : UnitTest f) (δ) : UnitTest (fun x => nearMark δ (f x)) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const hf.meas) measurable_const
    measurable_const,?_,?_⟩ <;> intro x <;> unfold nearMark <;> split <;> norm_num

theorem tinyMark_unit (hf : UnitTest f) (δ) : UnitTest (fun x => tinyMark δ (f x)) := by
  refine ⟨Measurable.ite ((measurableSet_lt measurable_const hf.meas).inter
    (measurableSet_lt hf.meas measurable_const)) measurable_const measurable_const,?_,?_⟩ <;>
    intro x <;> unfold tinyMark <;> split <;> norm_num

theorem farBonus_bdd (hf : UnitTest f) (a δ) : BTest (fun x => farBonus a δ (f x)) := by
  have hl : BTest (fun x => farLog a δ (f x)) := by
    refine ⟨(farLog_meas _ _).comp hf.meas,2,fun x => ?_⟩
    obtain ⟨h₁,h₂⟩ := farLog_bounds ⟨hf.lo x,hf.hi x⟩ a δ
    exact (abs_of_nonneg h₁).trans_le h₂
  have hc : UnitTest (fun x => farCube a δ (f x)) :=
    ⟨(farCube_meas _ _).comp hf.meas,fun x => (farCube_bounds ⟨hf.lo x,hf.hi x⟩ a δ).1,
      fun x => (farCube_bounds ⟨hf.lo x,hf.hi x⟩ a δ).2⟩
  exact hl.add (hc.bdd.scale _)

theorem longDev_bdd (hf : UnitTest f) {m : ℝ} (hm : m ∈ Icc (0:ℝ) 1) (δ) :
    BTest (fun x => longDev δ m (f x)) :=
  ⟨(longDev_meas _ _).comp hf.meas,1,fun x => longDev_abs ⟨hf.lo x,hf.hi x⟩ hm δ⟩

end Midpoint
