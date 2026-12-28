-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.WeightedDelta

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

/-- Only functions with values between zero and one are needed for the set estimate. -/
structure UnitTest {α : Type} [MeasurableSpace α] (f : α → ℝ) : Prop where
  meas : Measurable f
  lo : ∀ x, 0 ≤ f x
  hi : ∀ x, f x ≤ 1

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {f g : α → ℝ}

theorem UnitTest.abs (hf : UnitTest f) (x) : |f x| ≤ 1 := by
  rw [abs_of_nonneg (hf.lo x)]
  exact hf.hi x

theorem UnitTest.int (hf : UnitTest f) {μ : Measure α} [IsFiniteMeasure μ] :
    Integrable f μ := bound_int hf.meas hf.abs

theorem UnitTest.comp (hf : UnitTest f) {p : β → α} (hp : Measurable p) :
    UnitTest (fun x => f (p x)) := ⟨hf.meas.comp hp,fun _ => hf.lo _,fun _ => hf.hi _⟩

theorem UnitTest.mul (hf : UnitTest f) (hg : UnitTest g) :
    UnitTest (fun x => f x * g x) :=
  ⟨hf.meas.mul hg.meas,fun _ => mul_nonneg (hf.lo _) (hg.lo _),
    fun x => (mul_le_of_le_one_left (hg.lo x) (hf.hi x)).trans (hg.hi x)⟩

theorem UnitTest.rpow (hf : UnitTest f) {q : ℝ} (hq : 0 ≤ q) :
    UnitTest (fun x => f x ^ q) :=
  ⟨hf.meas.pow_const q,fun _ => Real.rpow_nonneg (hf.lo _) _,
    fun _ => Real.rpow_le_one (hf.lo _) (hf.hi _) hq⟩

theorem UnitTest.avg {μ : Measure β} [IsProbabilityMeasure μ] {F : α × β → ℝ}
    (hf : UnitTest F) : UnitTest (fun x => ∫ y, F (x,y) ∂μ) := by
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable,
    fun x => integral_nonneg fun y => hf.lo _, fun x => ?_⟩
  have hi := (hf.comp (measurable_prodMk_left (x := x))).int (μ := μ)
  simpa using (integral_mono hi (integrable_const (1:ℝ)) fun y => hf.hi (x,y))

def scalarMid (z : ℝ × ℝ) : ℝ := (z.1+z.2)/2

def paired : Measure (ℝ × ℝ) := Face.marginal.prod Face.marginal
instance : IsProbabilityMeasure paired := by unfold paired; infer_instance

def onPair (n : ℕ) := (Face.μ n).prod (Face.μ n)
instance (n : ℕ) : IsProbabilityMeasure (onPair n) := by unfold onPair; infer_instance

/-- Bilinear formulation, with the same joint distribution on both sides. -/
def ScalarNorm (q : ℝ) (even : Prop) : Prop :=
  ∀ f g : ℝ → ℝ, UnitTest f → UnitTest g → (even → ∀ t, g (-t) = g t) →
    (∫ z, f z.1 * g (scalarMid z) ∂paired) ≤
    (∫ z, f z.1 ^ q ∂paired) ^ q⁻¹ *
    (∫ z, g (scalarMid z) ^ (2:ℝ) ∂paired) ^ (2:ℝ)⁻¹

def SignTest {n : ℕ} (g : Density n) : Prop :=
  ∀ x y : Space n, (∀ i, |y i| = |x i|) → g y = g x

def PairNorm (n : ℕ) (q : ℝ) (even : Prop) : Prop :=
  ∀ f g : Density n, UnitTest f → UnitTest g → (even → SignTest g) →
    (∫ z, f z.1 * g (mid z) ∂onPair n) ≤
    (∫ z, f z.1 ^ q ∂onPair n) ^ q⁻¹ *
    (∫ z, g (mid z) ^ (2:ℝ) ∂onPair n) ^ (2:ℝ)⁻¹

variable {n : ℕ}
def sectionNorm (p : ℝ × ℝ → ℝ) (q : ℝ) (f : Density (n+1)) (x : Space n) :=
  (∫ z, f (Fin.cons (p z) x) ^ q ∂paired) ^ q⁻¹

theorem cons_meas {p : α → ℝ} {x : α → Space n} (hp : Measurable p) (hx : Measurable x) :
    Measurable (fun a => (Fin.cons (p a) (x a) : Space (n+1))) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simpa using hp
  | succ i => simpa [Function.comp_def] using (measurable_pi_apply i).comp hx

theorem sectionNorm_unit {f : Density (n+1)} {p : ℝ × ℝ → ℝ} (hp : Measurable p)
    {q : ℝ} (hq : 0 < q) (hf : UnitTest f) : UnitTest (sectionNorm p q f) := by
  have hm : Measurable (fun z : Space n × (ℝ × ℝ) => (Fin.cons (p z.2) z.1 : Space (n+1))) :=
    cons_meas (hp.comp measurable_snd) measurable_fst
  exact ((hf.comp hm).rpow hq.le).avg.rpow (inv_nonneg.mpr hq.le)

theorem sectionNorm_power {f : Density (n+1)} {p : ℝ × ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hf : UnitTest f) (x : Space n) :
    sectionNorm p q f x ^ q = ∫ z, f (Fin.cons (p z) x) ^ q ∂paired := by
  unfold sectionNorm
  rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (hf.lo _) _),
    inv_mul_cancel₀ hq.ne', Real.rpow_one]

theorem sectionNorm_sign {g : Density (n+1)} (hg : SignTest g) {p : ℝ × ℝ → ℝ} {q : ℝ} :
    SignTest (sectionNorm p q g) := by
  intro x y h
  have he (t : ℝ) : g (Fin.cons t y) = g (Fin.cons t x) := by
    refine hg _ _ ?_
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using h i
  simp only [sectionNorm, he]

theorem cons_sign {g : Density (n+1)} (hg : SignTest g) (x : Space n) (t : ℝ) :
    g (Fin.cons (-t) x) = g (Fin.cons t x) := by
  refine hg _ _ ?_
  intro i
  cases i using Fin.cases <;> simp

theorem pair_zero {q : ℝ} (hq : 0 < q) (even : Prop) : PairNorm 0 q even := by
  intro f g hf hg _
  have hu (z : Space 0 × Space 0) : f z.1 = f 0 := congrArg f (Subsingleton.elim _ _)
  have hv (z : Space 0 × Space 0) : g (mid z) = g 0 := congrArg g (Subsingleton.elim _ _)
  simp_rw [hu, hv]
  simp only [integral_const,probReal_univ,one_smul,← Real.rpow_mul (hf.lo _),
    ← Real.rpow_mul (hg.lo _),mul_inv_cancel₀ hq.ne',mul_inv_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),
    Real.rpow_one,le_refl]

end Midpoint
