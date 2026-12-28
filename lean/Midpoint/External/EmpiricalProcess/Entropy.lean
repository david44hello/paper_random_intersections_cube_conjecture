/-
Copyright (c) 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
Selected declarations from EmpiricalProcess/Probability/EntropyMethod.lean.
This version changes the imports, adds the module header and omits unrelated results.
-/
module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace EmpiricalProcess.EntropyMethod

open MeasureTheory ProbabilityTheory Real Set

universe u

/-! ### Entropy -/

section Entropy

variable {α : Type*} [MeasurableSpace α]

/-- The entropy `Ent(Z) = E Z log Z − EZ log EZ` of a (positive) random variable `Z`
(Problem 2.15.3, p. 375). -/
noncomputable def entropy (μ : Measure α) (Z : α → ℝ) : ℝ :=
  ∫ x, Z x * log (Z x) ∂μ - (∫ x, Z x ∂μ) * log (∫ x, Z x ∂μ)

/-- A measurable function bounded in absolute value is integrable for a finite measure. -/
theorem integrable_of_measurable_abs_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- The integral of a function with values in `[c, C]` against a probability measure lies in
`[c, C]`. -/
theorem integral_mem_Icc {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {c C : ℝ} (hfc : ∀ x, f x ∈ Icc c C) : ∫ x, f x ∂μ ∈ Icc c C := by
  have hC : ∀ x, |f x| ≤ |c| + |C| := fun x => by
    rcases hfc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hi := integrable_of_measurable_abs_le (μ := μ) hf hC
  constructor
  · calc c = ∫ _x, c ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const c) hi fun x => (hfc x).1
  · calc ∫ x, f x ∂μ ≤ ∫ _x, C ∂μ := integral_mono hi (integrable_const C) fun x => (hfc x).2
      _ = C := by simp

/-- A bound on `|log z|` on `[c, C]`. -/
theorem abs_log_le {c C z : ℝ} (hc : 0 < c) (hz : z ∈ Icc c C) :
    |log z| ≤ |log c| + |log C| := by
  have h1 : log c ≤ log z := log_le_log hc hz.1
  have h2 : log z ≤ log C := log_le_log (hc.trans_le hz.1) hz.2
  rw [abs_le]; constructor <;> cases abs_cases (log c) <;> cases abs_cases (log C) <;> linarith

/-- A bound on `|z log z|` on `[c, C]`. -/
theorem abs_mul_log_le {c C z : ℝ} (hc : 0 < c) (hz : z ∈ Icc c C) :
    |z * log z| ≤ C * (|log c| + |log C|) := by
  rw [abs_mul, abs_of_pos (hc.trans_le hz.1)]
  exact mul_le_mul hz.2 (abs_log_le hc hz) (abs_nonneg _) ((hc.trans_le hz.1).le.trans hz.2)

/-- `x ↦ f x log f x` is measurable. -/
theorem measurable_mul_log {f : α → ℝ} (hf : Measurable f) :
    Measurable fun x => f x * log (f x) := hf.mul hf.log

/-- The entropy of a function with values in `[c, C]` is bounded by `2C(|log c| + |log C|)`. -/
theorem abs_entropy_le {μ : Measure α} [IsProbabilityMeasure μ] {Z : α → ℝ} (hZ : Measurable Z)
    {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C) :
    |entropy μ Z| ≤ 2 * (C * (|log c| + |log C|)) := by
  have h1 : |∫ x, Z x * log (Z x) ∂μ| ≤ C * (|log c| + |log C|) := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := C * (|log c| + |log C|))
      (f := fun x => Z x * log (Z x)) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact abs_mul_log_le hc (hZc x))
    rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have h2 := abs_mul_log_le hc (integral_mem_Icc (μ := μ) hZ hZc)
  unfold entropy
  calc _ ≤ |∫ x, Z x * log (Z x) ∂μ| + |(∫ x, Z x ∂μ) * log (∫ x, Z x ∂μ)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- Young's inequality for `u log u`: `uw ≤ u log u − u + eʷ` for `u > 0`. -/
theorem mul_le_mul_log_sub_add_exp {u w : ℝ} (hu : 0 < u) : u * w ≤ u * log u - u + exp w := by
  have h := Real.add_one_le_exp (w - log u)
  rw [exp_sub, exp_log hu, le_div_iff₀ hu] at h
  nlinarith

/-- The duality bound for entropy (**Problem 2.15.3(i)**, p. 375, the easy half): if
`E eᵂ = 1`, then `E ZW ≤ Ent(Z)`. -/
theorem integral_mul_le_entropy {μ : Measure α} [IsProbabilityMeasure μ] {Z W : α → ℝ}
    (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C) (hW : Measurable W)
    {K : ℝ} (hWK : ∀ x, |W x| ≤ K) (hW1 : ∫ x, exp (W x) ∂μ = 1) :
    ∫ x, Z x * W x ∂μ ≤ entropy μ Z := by
  have hZi : Integrable Z μ := integrable_of_measurable_abs_le hZ (C := |c| + |C|) fun x => by
    rcases hZc x with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hLi : Integrable (fun x => Z x * log (Z x)) μ :=
    integrable_of_measurable_abs_le (measurable_mul_log hZ) fun x => abs_mul_log_le hc (hZc x)
  have hEi : Integrable (fun x => exp (W x)) μ :=
    integrable_of_measurable_abs_le hW.exp (C := exp K) fun x => by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.2 ((le_abs_self _).trans (hWK x))
  have hZWi : Integrable (fun x => Z x * W x) μ :=
    integrable_of_measurable_abs_le (hZ.mul hW) (C := (|c| + |C|) * K) fun x => by
      rw [abs_mul]
      refine mul_le_mul ?_ (hWK x) (abs_nonneg _) (by positivity)
      rcases hZc x with ⟨h1, h2⟩
      rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  set A := ∫ x, Z x ∂μ with hA
  have hAm := integral_mem_Icc (μ := μ) hZ hZc
  have hA0 : 0 < A := hc.trans_le hAm.1
  have hpt : ∀ x, Z x * W x ≤ Z x * log (Z x) - Z x * log A - Z x + A * exp (W x) := by
    intro x
    have hZ0 : 0 < Z x := hc.trans_le (hZc x).1
    have h := mul_le_mul_log_sub_add_exp (w := W x) (div_pos hZ0 hA0)
    rw [log_div hZ0.ne' hA0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hA0.le
    have e1 : A * (Z x / A * W x) = Z x * W x := by field_simp
    have e2 : A * (Z x / A * (log (Z x) - log A) - Z x / A + exp (W x)) =
        Z x * log (Z x) - Z x * log A - Z x + A * exp (W x) := by field_simp
    linarith
  have h1 : Integrable (fun x => Z x * log (Z x) - Z x * log A) μ := hLi.sub (hZi.mul_const _)
  have h2 : Integrable (fun x => Z x * log (Z x) - Z x * log A - Z x) μ := h1.sub hZi
  have h3 : Integrable (fun x => Z x * log A) μ := hZi.mul_const _
  have h4 : Integrable (fun x => A * exp (W x)) μ := hEi.const_mul A
  have hint : ∫ x, Z x * W x ∂μ ≤
      ∫ x, (Z x * log (Z x) - Z x * log A - Z x + A * exp (W x)) ∂μ :=
    integral_mono hZWi (h2.add h4) hpt
  rw [integral_add h2 h4, integral_sub h1 hZi, integral_sub hLi h3,
    integral_mul_const, integral_const_mul, hW1] at hint
  unfold entropy
  rw [← hA]
  linarith

end Entropy

/-! ### Tensorization of entropy -/

section Tensor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The entropy of the sections of a jointly measurable function is measurable. -/
theorem measurable_entropy_prod_right (ν : Measure β) [SFinite ν] {F : α × β → ℝ}
    (hF : Measurable F) : Measurable fun x => entropy ν (fun y => F (x, y)) := by
  unfold entropy
  have h1 := ((measurable_mul_log hF).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact h1.sub (h2.mul h2.log)

/-- The entropy of the sections of a jointly measurable function is measurable. -/
theorem measurable_entropy_prod_left (μ : Measure α) [SFinite μ] {F : α × β → ℝ}
    (hF : Measurable F) : Measurable fun y => entropy μ (fun x => F (x, y)) := by
  unfold entropy
  have h1 := ((measurable_mul_log hF).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have h2 := (hF.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  exact h1.sub (h2.mul h2.log)

/-- **Tensorization of entropy** for two factors (Problem 2.15.5, p. 376, `n = 2`):
`Ent_{μ⊗ν}(Z) ≤ ∫ Ent_μ(Z(·, y)) dν(y) + ∫ Ent_ν(Z(x, ·)) dμ(x)`. -/
theorem entropy_prod_le {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {Z : α × β → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c)
    (hZc : ∀ p, Z p ∈ Icc c C) :
    entropy (μ.prod ν) Z ≤
      ∫ y, entropy μ (fun x => Z (x, y)) ∂ν + ∫ x, entropy ν (fun y => Z (x, y)) ∂μ := by
  set K := C * (|log c| + |log C|) with hK
  set L := |log c| + |log C| with hL
  have hZabs : ∀ p, |Z p| ≤ |c| + |C| := fun p => by
    rcases hZc p with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hZi : Integrable Z (μ.prod ν) := integrable_of_measurable_abs_le hZ hZabs
  have hLi : Integrable (fun p => Z p * log (Z p)) (μ.prod ν) :=
    integrable_of_measurable_abs_le (measurable_mul_log hZ) fun p => abs_mul_log_le hc (hZc p)
  set Y : β → ℝ := fun y => ∫ x, Z (x, y) ∂μ with hY
  have hYm : Measurable Y := (hZ.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hYc : ∀ y, Y y ∈ Icc c C := fun y =>
    integral_mem_Icc (hZ.comp measurable_prodMk_right) fun x => hZc (x, y)
  have hYi : Integrable Y ν := integrable_of_measurable_abs_le hYm (C := |c| + |C|) fun y => by
    rcases hYc y with ⟨h1, h2⟩
    rw [abs_le]; constructor <;> cases abs_cases c <;> cases abs_cases C <;> linarith
  have hYLi : Integrable (fun y => Y y * log (Y y)) ν :=
    integrable_of_measurable_abs_le (measurable_mul_log hYm) fun y => abs_mul_log_le hc (hYc y)
  set m := ∫ y, Y y ∂ν with hm
  have hmZ : ∫ p, Z p ∂(μ.prod ν) = m := integral_prod_symm Z hZi
  have hmc : m ∈ Icc c C := integral_mem_Icc hYm hYc
  have hm0 : 0 < m := hc.trans_le hmc.1
  -- the first term
  have hInner : Integrable (fun y => ∫ x, Z (x, y) * log (Z (x, y)) ∂μ) ν :=
    integrable_of_measurable_abs_le
      (((measurable_mul_log hZ).stronglyMeasurable.integral_prod_left' (μ := μ)).measurable)
      (C := K) fun y => by
        have := norm_integral_le_of_norm_le_const (μ := μ) (C := K)
          (f := fun x => Z (x, y) * log (Z (x, y))) (Filter.Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs]; exact abs_mul_log_le hc (hZc (x, y)))
        rwa [Real.norm_eq_abs, probReal_univ, mul_one] at this
  have hstep1 : ∫ y, entropy μ (fun x => Z (x, y)) ∂ν =
      ∫ p, Z p * log (Z p) ∂(μ.prod ν) - ∫ y, Y y * log (Y y) ∂ν := by
    unfold entropy
    rw [integral_sub hInner hYLi, integral_prod_symm _ hLi]
  -- the second term: `Ent_ν(Y) ≤ ∫ Ent_ν(Z(x, ·)) dμ`
  set W : β → ℝ := fun y => log (Y y) - log m with hW
  have hWm : Measurable W := hYm.log.sub measurable_const
  have hWK : ∀ y, |W y| ≤ 2 * L := fun y => by
    have h1 := abs_log_le hc (hYc y)
    have h2 := abs_log_le hc hmc
    calc |W y| ≤ |log (Y y)| + |log m| := abs_sub _ _
      _ ≤ _ := by rw [hL] at *; linarith
  have hW1 : ∫ y, exp (W y) ∂ν = 1 := by
    have : ∀ y, exp (W y) = Y y / m := fun y => by
      rw [hW, exp_sub, exp_log (hc.trans_le (hYc y).1), exp_log hm0]
    simp_rw [this]
    rw [integral_div, ← hm, div_self hm0.ne']
  have hentY : entropy ν Y = ∫ y, Y y * W y ∂ν := by
    unfold entropy
    simp_rw [hW, mul_sub]
    rw [integral_sub hYLi (hYi.mul_const _), integral_mul_const, ← hm]
  have hZW : Integrable (fun p : α × β => Z p * W p.2) (μ.prod ν) :=
    integrable_of_measurable_abs_le (hZ.mul (hWm.comp measurable_snd)) (C := (|c| + |C|) * (2 * L))
      fun p => by
        rw [abs_mul]; exact mul_le_mul (hZabs p) (hWK _) (abs_nonneg _) (by positivity)
  have hswap : ∫ y, Y y * W y ∂ν = ∫ x, ∫ y, Z (x, y) * W y ∂ν ∂μ := by
    have e1 : ∀ y, Y y * W y = ∫ x, Z (x, y) * W y ∂μ := fun y => by
      rw [hY, integral_mul_const]
    simp_rw [e1]
    rw [← integral_prod_symm (fun p : α × β => Z p * W p.2) hZW,
      integral_prod (fun p : α × β => Z p * W p.2) hZW]
  have hentx : Integrable (fun x => entropy ν (fun y => Z (x, y))) μ :=
    integrable_of_measurable_abs_le (measurable_entropy_prod_right ν hZ) fun x =>
      abs_entropy_le (hZ.comp measurable_prodMk_left) hc fun y => hZc (x, y)
  have hinner2 : Integrable (fun x => ∫ y, Z (x, y) * W y ∂ν) μ := hZW.integral_prod_left
  have hstep2 : entropy ν Y ≤ ∫ x, entropy ν (fun y => Z (x, y)) ∂μ := by
    rw [hentY, hswap]
    exact integral_mono hinner2 hentx fun x =>
      integral_mul_le_entropy (hZ.comp measurable_prodMk_left) hc (fun y => hZc (x, y)) hWm hWK hW1
  -- assemble
  have hent : entropy (μ.prod ν) Z = ∫ y, entropy μ (fun x => Z (x, y)) ∂ν + entropy ν Y := by
    rw [hstep1]
    unfold entropy
    rw [hmZ, ← hm]
    ring
  rw [hent]
  linarith

end Tensor

section TensorPi

variable {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)]

/-- The entropy of `Z` in the coordinate `i` with the other coordinates of `x` fixed:
`Entᵢ(Z)(x) = Ent_{Pᵢ}(a ↦ Z(x with xᵢ := a))` (Problem 2.15.5, p. 376). -/
noncomputable def coordEntropy (P : ∀ i, Measure (E i)) (i : Fin n) (Z : (∀ i, E i) → ℝ)
    (x : ∀ i, E i) : ℝ :=
  entropy (P i) (fun a => Z (Function.update x i a))

/-- The coordinate entropy is measurable in the fixed coordinates. -/
theorem measurable_coordEntropy (P : ∀ i, Measure (E i)) [∀ i, SFinite (P i)] (i : Fin n)
    {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) : Measurable (coordEntropy P i Z) :=
  measurable_entropy_prod_right (P i)
    (F := fun p : (∀ i, E i) × E i => Z (Function.update p.1 i p.2))
    (hZ.comp measurable_update')

/-- A bound on the coordinate entropy of a function with values in `[c, C]`. -/
theorem abs_coordEntropy_le (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)] (i : Fin n)
    {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c) (hZc : ∀ x, Z x ∈ Icc c C)
    (x : ∀ i, E i) : |coordEntropy P i Z x| ≤ 2 * (C * (|log c| + |log C|)) :=
  abs_entropy_le (hZ.comp (measurable_update x)) hc fun _ => hZc _

/-- The coordinate entropy of a function with values in `[c, C]` is integrable. -/
theorem integrable_coordEntropy (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : Fin n) {Z : (∀ i, E i) → ℝ} (hZ : Measurable Z) {c C : ℝ} (hc : 0 < c)
    (hZc : ∀ x, Z x ∈ Icc c C) {μ : Measure (∀ i, E i)} [IsFiniteMeasure μ] :
    Integrable (coordEntropy P i Z) μ :=
  integrable_of_measurable_abs_le (measurable_coordEntropy P i hZ)
    (abs_coordEntropy_le P i hZ hc hZc)

end TensorPi

private lemma integrable_section_entropy {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : A × B → ℝ} (hF : Measurable F) {c C : ℝ} (hc : 0 < c) (hFc : ∀ x, F x ∈ Icc c C) :
    Integrable (fun a => entropy ν fun b => F (a, b)) μ :=
  integrable_of_measurable_abs_le (measurable_entropy_prod_right ν hF) fun a =>
    abs_entropy_le (μ := ν) (Z := fun b => F (a, b)) (hF.comp measurable_prodMk_left)
      hc fun b => hFc (a, b)

/-- **Tensorization of entropy**, **Problem 2.15.5** (p. 376): for a measurable `Z` with values
in `[c, C]` (`c > 0`) on a finite product of probability spaces,
`Ent(Z) ≤ ∑ᵢ E Entᵢ(Z)`. -/
theorem entropy_pi_le :
    ∀ {n : ℕ} {E : Fin n → Type u} [∀ i, MeasurableSpace (E i)] (P : ∀ i, Measure (E i))
      [∀ i, IsProbabilityMeasure (P i)] {Z : (∀ i, E i) → ℝ}, Measurable Z →
      ∀ {c C : ℝ}, 0 < c → (∀ x, Z x ∈ Icc c C) →
      entropy (Measure.pi P) Z ≤ ∑ i, ∫ x, coordEntropy P i Z x ∂Measure.pi P
  | 0, E, _, P, _, Z, _, c, C, _, _ => by
    simp [entropy, integral_unique]
  | n + 1, E, _, P, _, Z, hZ, c, C, hc, hZc => by
    classical
    set ν := Measure.pi fun j => P (Fin.succAbove 0 j)
    have hν : IsProbabilityMeasure ν := by simp only [ν]; infer_instance
    have hmp := (measurePreserving_piFinSuccAbove P 0).symm
    set e := MeasurableEquiv.piFinSuccAbove E 0
    have he : ∀ p : E 0 × ∀ j, E (Fin.succAbove 0 j), e.symm p = Fin.insertNth 0 p.1 p.2 :=
      fun p => rfl
    have hW : Measurable fun p => Z (e.symm p) := hZ.comp e.symm.measurable
    have hW' : ∀ a, Measurable fun y => Z (Fin.insertNth 0 a y) := fun a =>
      hW.comp measurable_prodMk_left
    have hright := integrable_section_entropy (P 0) ν (F := fun p => Z (e.symm p))
      hW hc (fun p => hZc (e.symm p))
    have h1 : entropy (Measure.pi P) Z = entropy ((P 0).prod ν) (fun p => Z (e.symm p)) := by
      simp only [entropy]
      rw [← hmp.integral_comp' (g := fun x => Z x * log (Z x)), ← hmp.integral_comp' (g := Z)]
    have h2 := entropy_prod_le hW hc (fun p => hZc (e.symm p)) (μ := P 0) (ν := ν)
    -- the coordinates `succAbove 0 j`
    have hkey : ∀ (j : Fin n) a y,
        coordEntropy (fun j => P (Fin.succAbove 0 j)) j (fun y => Z (Fin.insertNth 0 a y)) y =
          coordEntropy P (Fin.succAbove 0 j) Z (e.symm (a, y)) := fun j a y => by
      simp only [coordEntropy, he, Fin.insertNth_update]
    have hGi : ∀ i : Fin (n + 1), Integrable (fun p => coordEntropy P i Z (e.symm p))
        ((P 0).prod ν) := fun i =>
      integrable_of_measurable_abs_le ((measurable_coordEntropy P i hZ).comp e.symm.measurable)
        fun p => abs_coordEntropy_le P i hZ hc hZc _
    have hGint : ∀ i : Fin (n + 1), ∫ x, coordEntropy P i Z x ∂Measure.pi P =
        ∫ a, ∫ y, coordEntropy P i Z (e.symm (a, y)) ∂ν ∂(P 0) := fun i => by
      rw [← hmp.integral_comp' (g := coordEntropy P i Z), integral_prod _ (hGi i)]
    have h3 : ∫ a, entropy ν (fun y => Z (e.symm (a, y))) ∂(P 0) ≤
        ∑ j : Fin n, ∫ x, coordEntropy P (Fin.succAbove 0 j) Z x ∂Measure.pi P := by
      have hIi : ∀ j : Fin n,
          Integrable (fun a => ∫ y, coordEntropy P (Fin.succAbove 0 j) Z (e.symm (a, y)) ∂ν)
            (P 0) := fun j => (hGi _).integral_prod_left
      simp_rw [hGint]
      rw [← integral_finsetSum _ fun j _ => hIi j]
      refine integral_mono hright (integrable_finsetSum Finset.univ fun j _ => hIi j) fun a => ?_
      have := entropy_pi_le (fun j => P (Fin.succAbove 0 j)) (hW' a) hc (fun y => hZc _)
      simp only [hkey] at this
      exact this
    have h4 : ∫ y, entropy (P 0) (fun a => Z (e.symm (a, y))) ∂ν =
        ∫ x, coordEntropy P 0 Z x ∂Measure.pi P := by
      rw [← hmp.integral_comp' (g := coordEntropy P 0 Z), integral_prod_symm _ (hGi 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [coordEntropy, he, Fin.update_insertNth, integral_const, probReal_univ, one_smul]
    rw [h1, Fin.sum_univ_succAbove _ 0]
    linarith

end EmpiricalProcess.EntropyMethod
