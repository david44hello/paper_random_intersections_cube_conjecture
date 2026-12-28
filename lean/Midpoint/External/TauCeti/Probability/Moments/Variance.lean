/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Variance
public import Midpoint.External.TauCeti.Probability.Moments.Mixture
import Midpoint.External.TauCeti.MeasureTheory.Function.Lp.Iterated
import Midpoint.External.TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import Midpoint.External.TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Midpoint.External.TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Midpoint.External.TauCeti.Probability.Moments.Covariance.Basic
public import Midpoint.External.TauCeti.Analysis.SpecialFunctions.Pow.NNReal
public import Midpoint.External.TauCeti.MeasureTheory.Integral.Bochner.Holder

/-!
# The mean squared distance between two independent copies and nonzero-variance bounds

Let `f` be a square-integrable function, with values in a real Hilbert space, on a finite measure
space `(α, μ)`. Then

`∫∫ ‖f x - f y‖² dμ(x) dμ(y) = 2 (μ(α) ∫ ‖f‖² dμ - ‖∫ f dμ‖²)`.

For a probability measure the right-hand side is twice the variance `∫ ‖f‖² dμ - ‖∫ f dμ‖²` of
`f`, the trace of its covariance: the mean squared distance between two independent samples of `f`
is twice its variance. Expanding `‖u - v‖² = ‖u‖² + ‖v‖² - 2 ⟪u, v⟫`, the cross term integrates
to `‖∫ f dμ‖²` because the two coordinates are integrated separately.

This identity is what turns the strong-convexity remainder of an interaction energy along a
transport plan, an integral over pairs of transported pairs, into the variance of the
displacement.

Conditioning a probability measure on measurable events whose masses tend to one changes the
variance of a square-integrable function arbitrarily little: the variances under the conditional
measures converge to the variance. Truncating a square-integrable law to growing balls is the
typical instance.

The file also records two consequences of nonzero variance `Var[X; μ] ≠ 0` on a finite measure
space: strict positivity of the integral (expectation on a probability space) of an almost
everywhere strongly measurable, almost everywhere nonnegative real function, and nondegeneracy
`μ {ω | X ω = 0} < μ univ` of a real-valued function. For a family of square-integrable real
functions on finite measure spaces, the deviation of each from its own integral (its mean when the
measure is a probability measure) tends to zero in measure when the variances tend to zero
(Chebyshev), and almost everywhere on a fixed finite measure space when the variances are summable
(Borel--Cantelli); the integrals themselves may vary and need not converge.

On a probability space, the standardized variable `(X - E[X]) / √Var[X]` has mean `0`, and second
moment `1` when the variance is nonzero: these are the normalizations under which central and
local limit theorems are stated. Its mean absolute deviation `E|X - E[X]|` is at most its standard
deviation `√Var[X]`.

## Main statements

* `MeasureTheory.MemLp.integrable_norm_sub_sq_prod`: for `f ∈ L²(μ)` and a finite measure `μ`,
  the function `(x, y) ↦ ‖f x - f y‖²` is integrable for `μ ⊗ μ`.
* `TauCeti.integral_norm_sub_sq_prod`: the identity above.
* `MeasureTheory.MemLp.tendsto_integral_norm_sub_integral_sq_cond`: for events `A i` of masses
  tending to one, the variances of `f` under the conditional measures `μ[|A i]` tend to its
  variance.
* `MeasureTheory.MeasurePreserving.evariance_fun_comp`: the variance is invariant under
  composition with a measure-preserving measurable embedding.
* `ProbabilityTheory.variance_eq_norm_sub_const_sq`: for `f ∈ L²(μ)` on a finite measure space,
  `Var[f; μ] = ‖f - ∫ f dμ‖²`.
* `MeasureTheory.Measure.norm_starProjection_meanZeroL2_sq_eq_variance`: on a probability space,
  the squared `L²` norm of the projection onto `L²₀(P)` equals the variance.
* `ProbabilityTheory.tendsto_variance_of_tendsto_eLpNorm_sub`: variance is continuous under
  L² convergence on a finite measure space.
* `ProbabilityTheory.integral_sub_sq_eq_variance_add`: the bias–variance decomposition
  `E (X - c)² = Var X + (E X - c)²` on a probability space.
* `TauCeti.variance_eq_integral_sq_add`: the variance of a square-integrable function under a
  finite measure of mass `m` is `∫ X² + (m - 2) (∫ X)²`.
* `TauCeti.variance_fintype`: on a finite space with measurable singletons, the variance under a
  finite measure is `∑ x, μ {x} (X x - ∫ X dμ)²`.
* `TauCeti.sum_measureReal_mul_sub_integral`: on a finite space with measurable singletons, a
  function centred at its integral under a probability measure has `∑ x, μ {x} (X x - ∫ X dμ) = 0`.
* `TauCeti.variance_le_mul_variance_of_measureReal_le`: on a finite space, `μ {x} ≤ c ν {x}` for
  every state bounds the variance under a probability measure `μ` by `c` times that under `ν`.
* `TauCeti.variance_indicator_one`: the indicator of a measurable set `s` has variance
  `μ s (1 - μ s)` under a probability measure.
* `TauCeti.exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one`: on a finite
  probability space with measurable singletons and no atom of full mass, some real function has
  nonzero variance.
* `TauCeti.integral_eq_zero_of_evariance_ne_top` and `TauCeti.lintegral_enorm_sq_le_evariance`:
  under a measure of infinite mass, a function of finite extended variance has integral `0`, and
  the lower integral of `‖X‖ₑ ^ 2` is at most the extended variance of `X`.
* `TauCeti.memLp_two_of_evariance_ne_top`: under any measure, an almost everywhere strongly
  measurable function of finite extended variance is square-integrable.
* `TauCeti.Probability.evariance_prod_eq`: the law of total variance on the product of a finite
  measure and a probability measure, for any almost everywhere strongly measurable function.
* `TauCeti.Probability.lintegral_enorm_sq_prod_le_lintegral_evariance`: if the second factor of a
  product has infinite mass, the second moment of any function on the product is at most the lower
  integral of the extended variances of its sections in the second coordinate.
* `TauCeti.Probability.memLp_two_prod_of_lintegral_evariance_ne_top`: an almost everywhere strongly
  measurable function on a product of two s-finite measures is square-integrable if the lower
  integrals of the extended variances of its sections in both coordinates are finite.
* `TauCeti.Probability.memLp_two_prod_of_evariance_ne_top`: an almost everywhere strongly measurable
  function on the product of any measure and an s-finite measure is square-integrable if the lower
  integral of the extended variances of its sections in the second coordinate is finite and the
  extended variance of their integrals is finite.
* `MeasureTheory.Integrable.evariance_integral_prod_le`: for a function integrable on the product
  of two s-finite measures, the extended variance of its integral over the second factor is at
  most the mass of that factor times the lower integral of the extended variances of its sections
  in the first coordinate.
* `TauCeti.Probability.evariance_prod_le`: the two-factor Efron–Stein bound for a function that is
  almost everywhere strongly measurable on the product of an s-finite measure and a probability
  measure.
* `TauCeti.Probability.variance_weighted_coordinate_sum`,
  `TauCeti.Probability.variance_weighted_coordinate_sum_of_covariance_eq_zero` and
  `TauCeti.Probability.measure_weighted_coordinate_sum_sub_integral_ge`: variance and Chebyshev
  bounds for weighted sums of square-integrable variables that are pairwise independent or
  pairwise uncorrelated.
* `TauCeti.Probability.tendsto_measure_abs_sub_integral_ge_of_tendsto_variance`: vanishing
  variances imply that the deviations of square-integrable functions from their own integrals
  (their means when each measure is a probability measure) tend to zero in measure, including on
  varying finite measure spaces.
* `TauCeti.Probability.ae_tendsto_sub_integral_of_summable_variance`: on a finite measure space,
  summable variances imply that the deviations of square-integrable functions from their own
  integrals (their means when the measure is a probability measure) tend to zero almost everywhere.
* `MeasureTheory.AEStronglyMeasurable.integral_pos_of_nonneg_ae_of_variance_ne_zero`: on a finite
  measure space, an almost everywhere strongly measurable, almost everywhere nonnegative real
  function with nonzero variance has strictly positive integral.
* `TauCeti.measure_setOf_eq_zero_lt_measure_univ_of_variance_ne_zero`: on a finite measure space,
  a real-valued function with nonzero variance satisfies `μ {ω | X ω = 0} < μ univ`.
* `TauCeti.integral_sub_integral_div_sqrt_variance` and
  `TauCeti.integral_sub_integral_div_sqrt_variance_sq`: the standardized variable
  `(X - E[X]) / √Var[X]` has mean `0` and, when the variance is nonzero, second moment `1`.
* `TauCeti.integral_abs_sub_integral_le_sqrt_variance`: the mean absolute deviation is at most
  the standard deviation, `E|X - E[X]| ≤ √Var[X]`.
-/

public section

open Filter _root_.MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory.AEStronglyMeasurable

/-- For an a.e. strongly measurable real function, its extended variance is the squared
extended L² seminorm of the function centered at its integral. -/
theorem evariance_eq_eLpNorm_sub_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) :
    evariance X μ = eLpNorm (fun ω ↦ X ω - ∫ x, X x ∂μ) 2 μ ^ 2 := by
  rw [evariance, TauCeti.eLpNorm_two_sq_eq_lintegral (f := fun ω ↦ X ω - ∫ x, X x ∂μ)
    (hX.sub aestronglyMeasurable_const)]

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

/-- Mathlib's variance of a square-integrable observable under a finite measure, expanded in terms
of the total mass: it is the integral of the square plus the mass minus `2`, times the square of
the integral. For a probability measure this is `variance_eq_sub`. -/
theorem variance_eq_integral_sq_add {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X : Ω → ℝ} (hX : MemLp X 2 ν) :
    variance X ν = ν[X ^ 2] + (ν.real Set.univ - 2) * ν[X] ^ 2 := by
  have hi := hX.integrable one_le_two
  rw [← covariance_self hX.aestronglyMeasurable.aemeasurable,
    covariance_eq_integral_mul_add hi hi (hX.integrable_mul hX), sq, sq]

section EVarianceNeTop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Under a measure of infinite total mass, an observable of finite extended variance has integral
`0`. Otherwise the observable would be integrable with a nonzero integral `m`, and by Markov's and
Chebyshev's inequalities the sets where `|X| ≥ |m| / 2` and where `|X - m| ≥ |m| / 2` would have
finite measure, although they cover the space. -/
theorem integral_eq_zero_of_evariance_ne_top (hμ : μ Set.univ = ∞) (hX : evariance X μ ≠ ∞) :
    μ[X] = 0 := by
  by_contra hm
  have hint : Integrable X μ := by
    by_contra h
    exact hm (integral_undef h)
  obtain ⟨c, hcval⟩ : ∃ c : ℝ≥0, (c : ℝ) = |μ[X]| / 2 := ⟨⟨_, by positivity⟩, rfl⟩
  have hc : (0 : ℝ) < c := hcval ▸ half_pos (abs_pos.mpr hm)
  have hcover : Set.univ ⊆ {ω | (c : ℝ) ≤ ‖X ω‖} ∪ {ω | (c : ℝ) ≤ |X ω - μ[X]|} := by
    intro ω _
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs, hcval] at h
    have := abs_sub (X ω) (X ω - μ[X])
    rw [sub_sub_cancel] at this
    linarith [h.1, h.2]
  refine hμ.not_lt ((measure_mono hcover).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hint.measure_norm_ge_lt_top hc, ?_⟩)))
  exact (meas_ge_le_evariance_div_sq hint.aestronglyMeasurable (NNReal.coe_pos.mp hc).ne').trans_lt
    (ENNReal.div_lt_top hX (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp hc).ne')))

/-- Under a measure of infinite total mass, the second moment `∫⁻ ‖X‖ₑ ^ 2` of any observable is
at most its extended variance: when the latter is finite, the integral of `X` vanishes. -/
theorem lintegral_enorm_sq_le_evariance (hμ : μ Set.univ = ∞) :
    ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ ≤ evariance X μ := by
  by_cases hX : evariance X μ = ∞
  · exact hX ▸ le_top
  · simp only [evariance, integral_eq_zero_of_evariance_ne_top hμ hX, sub_zero, le_rfl]

/-- An almost everywhere strongly measurable observable of finite extended variance is
square-integrable, under any measure. For a finite measure this is Mathlib's
`evariance_lt_top_iff_memLp`; under a measure of infinite mass the integral of the observable
vanishes, so its extended variance is its second moment. -/
theorem memLp_two_of_evariance_ne_top (hXm : AEStronglyMeasurable X μ)
    (hX : evariance X μ ≠ ∞) : MemLp X 2 μ := by
  by_cases hμ : μ Set.univ = ∞
  · exact hXm.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr
      ((lintegral_enorm_sq_le_evariance hμ).trans_lt hX.lt_top)
  · have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμ⟩
    exact (evariance_lt_top_iff_memLp hXm).mp hX.lt_top

end EVarianceNeTop

end TauCeti

namespace MeasureTheory.MeasurePreserving

open ProbabilityTheory
open scoped ENNReal

/-- The variance is invariant under composition with a measure-preserving measurable embedding. -/
theorem evariance_fun_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {e : Ω → Ω'} (he : MeasurePreserving e μ ν)
    (hem : MeasurableEmbedding e) (f : Ω' → ℝ) :
    ProbabilityTheory.evariance (fun x => f (e x)) μ = ProbabilityTheory.evariance f ν := by
  rw [evariance, evariance, he.integral_comp hem f]
  exact he.lintegral_comp_emb hem fun y => ‖f y - ∫ y', f y' ∂ν‖ₑ ^ 2

end MeasureTheory.MeasurePreserving

namespace TauCeti.Probability

section ProdSections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {π : Measure β}
  {F : α × β → ℝ}

/-- The extended variances, under an s-finite measure, of the sections in the second coordinate
of a measurable function on a product form a measurable function of the first coordinate. -/
theorem measurable_evariance_prod_right [SFinite π] (hF : Measurable F) :
    Measurable fun a => evariance (fun w => F (a, w)) π := by
  have hm : StronglyMeasurable fun a => ∫ w, F (a, w) ∂π :=
    hF.stronglyMeasurable.integral_prod_right'
  simpa only [evariance] using
    Measurable.lintegral_prod_right' (f := fun p : α × β => ‖F p - ∫ w, F (p.1, w) ∂π‖ₑ ^ 2)
      ((hF.sub (hm.measurable.comp measurable_fst)).eNorm.pow_const 2)

/-- The extended variances, under an s-finite measure, of the sections in the second coordinate
of a function that is almost everywhere strongly measurable on a product form an almost everywhere
measurable function of the first coordinate. -/
theorem aemeasurable_evariance_prod_right [SFinite π] (hF : AEStronglyMeasurable F (ν.prod π)) :
    AEMeasurable (fun a => evariance (fun w => F (a, w)) π) ν := by
  refine (measurable_evariance_prod_right (π := π)
    hF.stronglyMeasurable_mk.measurable).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hF.ae_eq_mk] with a ha
  exact (evariance_congr ha).symm

/-- If the second factor has infinite mass, then the second moment `∫⁻ ‖F‖ₑ ^ 2` of any function
on the product is at most the lower integral of the extended variances of its sections in the
second coordinate: by Tonelli's inequality and `lintegral_enorm_sq_le_evariance`. -/
theorem lintegral_enorm_sq_prod_le_lintegral_evariance (hπ : π Set.univ = ∞) :
    ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(ν.prod π) ≤ ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν :=
  (lintegral_prod_le _).trans (lintegral_mono fun _ => lintegral_enorm_sq_le_evariance hπ)

/-- If a function is almost everywhere strongly measurable on the product with an s-finite
measure, and the lower integral of the extended variances of its sections in the second coordinate
is finite, then almost every such section is square-integrable. -/
theorem ae_memLp_two_prod_right_of_lintegral_evariance_ne_top [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (h : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞) :
    ∀ᵐ a ∂ν, MemLp (fun w => F (a, w)) 2 π := by
  filter_upwards [ae_lt_top' (aemeasurable_evariance_prod_right hF) h, hF.prodMk_left]
    with a ha hma
  exact memLp_two_of_evariance_ne_top hma ha.ne

/-- If `F` is almost everywhere strongly measurable on the product of two s-finite measures, and
the lower integrals of the extended variances of its sections in either coordinate are both finite,
then `F` is square-integrable. -/
theorem memLp_two_prod_of_lintegral_evariance_ne_top [SFinite ν] [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (h₁ : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞)
    (h₂ : ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π ≠ ∞) : MemLp F 2 (ν.prod π) := by
  rcases eq_or_ne (ν Set.univ) ∞ with hν | hν
  · -- Under a first factor of infinite mass, the section extended variances in the first
    -- coordinate bound the second moment of `F`.
    refine hF.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr ?_
    rw [← lintegral_prod_swap]
    exact (lintegral_enorm_sq_prod_le_lintegral_evariance hν).trans_lt h₂.lt_top
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
  rcases eq_zero_or_neZero ν with rfl | hν
  · simp
  -- Centering each section in the first coordinate gives a square-integrable function.
  have hm : AEStronglyMeasurable (fun w => ∫ a, F (a, w) ∂ν) π :=
    hF.prod_swap.integral_prod_right'
  have hGm : AEStronglyMeasurable (fun p : α × β => F p - ∫ a, F (a, p.2) ∂ν) (ν.prod π) :=
    hF.sub hm.comp_snd
  have hGL : MemLp (fun p : α × β => F p - ∫ a, F (a, p.2) ∂ν) 2 (ν.prod π) := by
    refine hGm.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr ?_
    rw [lintegral_prod_symm _ (hGm.eNorm.pow_const 2)]
    simpa only [evariance] using h₂.lt_top
  -- Almost every section in the second coordinate is square-integrable, both before and after
  -- centering in the first coordinate, so the centering function is square-integrable.
  obtain ⟨a, ha, hsec⟩ := ((ae_memLp_two_prod_right_of_lintegral_evariance_ne_top hF h₁).and
    hGL.ae_memLp_prod_right).exists
  have hmL : MemLp (fun w => ∫ a, F (a, w) ∂ν) 2 π := by
    convert ha.sub hsec using 1
    ext w
    simp
  convert hGL.add (hmL.comp_snd ν) using 1
  ext p
  simp

/-- If an observable is almost everywhere strongly measurable on the product of any measure and an
s-finite measure, the lower integral of the extended variances of its sections in the second
coordinate is finite, and the extended variance of the integrals of those sections is finite, then
the observable is square-integrable. -/
theorem memLp_two_prod_of_evariance_ne_top [SFinite π]
    (hF : AEStronglyMeasurable F (ν.prod π))
    (hslice : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν ≠ ∞)
    (hmean : evariance (fun a => ∫ w, F (a, w) ∂π) ν ≠ ∞) : MemLp F 2 (ν.prod π) := by
  rcases eq_or_ne (π Set.univ) ∞ with hπ | hπ
  · -- Under a second factor of infinite mass, the section extended variances in the second
    -- coordinate bound the second moment of `F`.
    exact hF.memLp_two_iff_lintegral_enorm_sq_lt_top.mpr
      ((lintegral_enorm_sq_prod_le_lintegral_evariance hπ).trans_lt hslice.lt_top)
  have : IsFiniteMeasure π := ⟨lt_top_iff_ne_top.mpr hπ⟩
  have hsl := ae_memLp_two_prod_right_of_lintegral_evariance_ne_top hF hslice
  have hmL := memLp_two_of_evariance_ne_top hF.integral_prod_right' hmean
  have hvar : Integrable (fun a => variance (fun w => F (a, w)) π) ν := by
    simpa only [variance] using
      integrable_toReal_of_lintegral_ne_top (aemeasurable_evariance_prod_right hF) hslice
  -- Each section's second moment is its variance minus `(mass - 2)` times its squared integral.
  rw [memLp_two_iff_integrable_sq hF, integrable_prod_iff (f := fun p ↦ F p ^ 2) (hF.pow 2)]
  refine ⟨hsl.mono fun a ha => ha.integrable_sq,
    (hvar.sub (hmL.integrable_sq.const_mul (π.real Set.univ - 2))).congr ?_⟩
  filter_upwards [hsl] with a ha
  simp only [Pi.sub_apply, variance_eq_integral_sq_add ha, Real.norm_of_nonneg (sq_nonneg _),
    Pi.pow_apply]
  ring

/-- The law of total variance on the product of a finite measure and a probability measure: the
extended variance of `F` is the lower integral against the first factor of the extended variances
of its sections in the second coordinate plus the extended variance, under the first factor, of
its averages over the second coordinate. The observable `F` need only be almost everywhere strongly
measurable with respect to the product measure; when it is not square-integrable, both sides are
infinite. -/
theorem evariance_prod_eq [IsFiniteMeasure ν] [IsProbabilityMeasure π]
    (hF : AEStronglyMeasurable F (ν.prod π)) :
    evariance F (ν.prod π) = ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν +
      evariance (fun a => ∫ w, F (a, w) ∂π) ν := by
  by_cases hL : MemLp F 2 (ν.prod π)
  swap
  · rw [evariance_eq_top hF hL, eq_comm, ENNReal.add_eq_top]
    by_contra h
    exact hL (memLp_two_prod_of_evariance_ne_top hF (h ∘ .inl) (h ∘ .inr))
  let K : α → Measure (α × β) := fun a => π.map (Prod.mk a)
  have hK : AEMeasurable K ν := Measurable.map_prodMk_left.aemeasurable
  have hprob : ∀ᵐ a ∂ν, IsProbabilityMeasure (K a) :=
    .of_forall fun _ => inferInstance
  have hmass : ∀ᵐ a ∂ν, K a Set.univ ≤ (1 : ℝ≥0) := hprob.mono fun _ _ ↦ by simp
  have hbind : ν.bind K = ν.prod π := (Measure.prod_eq_of_sfinite ν π).symm
  have hX : MemLp F 2 (ν.bind K) := hbind ▸ hL
  have hae := ((Measure.memLp_two_bind_iff hK hX.aestronglyMeasurable).mp hX).1
  have hslice : ∀ᵐ a ∂ν, variance F (K a) = variance (fun w => F (a, w)) π ∧
      ∫ x, F x ∂K a = ∫ w, F (a, w) ∂π ∧ MemLp (fun w => F (a, w)) 2 π := by
    filter_upwards [hae] with a ha
    have hmp : AEMeasurable (Prod.mk a) π := measurable_prodMk_left.aemeasurable
    exact ⟨variance_map ha.aestronglyMeasurable.aemeasurable hmp,
      integral_map hmp ha.aestronglyMeasurable, ha.comp_of_map hmp⟩
  have hmean : MemLp (fun a => ∫ w, F (a, w) ∂π) 2 ν :=
    (Measure.memLp_integral_bind one_le_two hK hmass hX).ae_eq (hslice.mono fun a ha => ha.2.1)
  have hvarint : Integrable (fun a => variance (fun w => F (a, w)) π) ν := by
    refine (integrable_covariance_bind hK hmass hX hX).congr ?_
    filter_upwards [hae, hslice] with a ha hs
    rw [covariance_self ha.aestronglyMeasurable.aemeasurable, hs.1]
  have hlint : ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν =
      ENNReal.ofReal (∫ a, variance (fun w => F (a, w)) π ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hvarint
      (Filter.Eventually.of_forall fun a => variance_nonneg _ _)]
    refine lintegral_congr_ae ?_
    filter_upwards [hslice] with a ha
    exact (ofReal_variance ha.2.2).symm
  have hvar := variance_bind hK hprob hX
  rw [hbind] at hvar
  rw [hlint, ← ofReal_variance hmean, ← ofReal_variance hL,
    ← ENNReal.ofReal_add (integral_nonneg fun a => variance_nonneg _ _) (variance_nonneg _ _),
    hvar, integral_congr_ae (hslice.mono fun a ha => ha.1),
    variance_congr (hslice.mono fun a ha => ha.2.1)]

end ProdSections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {π : Measure β}
  [SFinite ν] [SFinite π] {F : α × β → ℝ}

/-- Jensen's inequality for the variance of an integral: for `F` integrable on the product of two
s-finite measures, the extended variance of its integral over the second coordinate is at most the
mass of the second factor times the lower integral over the second coordinate of the extended
variances of its sections in the first coordinate. For a probability measure on the second factor
this bounds the extended variance of the average by the lower integral of the extended variances of
the sections. The proof applies Minkowski's integral inequality in `L²` to the sections centered in
the first coordinate. -/
theorem _root_.MeasureTheory.Integrable.evariance_integral_prod_le
    (hint : Integrable F (ν.prod π)) :
    evariance (fun a => ∫ w, F (a, w) ∂π) ν ≤
      π Set.univ * ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
  -- Center each section in the first coordinate.
  set G : α → β → ℝ := fun a w => F (a, w) - ∫ a', F (a', w) ∂ν with hG_def
  have hmint : Integrable (fun w => ∫ a, F (a, w) ∂ν) π := hint.integral_prod_right
  have hG : AEStronglyMeasurable (Function.uncurry G) (ν.prod π) := hint.1.sub hmint.1.comp_snd
  -- The integrals of the centered sections over the second coordinate are the centered integrals.
  have hc : ∀ᵐ a ∂ν, (∫ w, F (a, w) ∂π) - ∫ a', ∫ w, F (a', w) ∂π ∂ν = ∫ w, G a w ∂π := by
    filter_upwards [hint.prod_right_ae] with a ha
    rw [hG_def, integral_sub ha hmint, ← integral_prod_symm _ hint, integral_prod _ hint]
  -- The squared `L²(ν)` seminorms of the centered sections are their extended variances.
  have hsec : ∀ᵐ w ∂π, eLpNorm (fun a => G a w) 2 ν ^ 2 = evariance (fun a => F (a, w)) ν := by
    filter_upwards [hint.1.prod_swap.prodMk_left] with w hw
    exact hw.evariance_eq_eLpNorm_sub_integral_sq.symm
  have hJ := rpow_lintegral_le_measure_univ_rpow_mul (μ := π)
    (u := fun w => eLpNorm (fun a => G a w) 2 ν) one_le_two
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hJ
  simp only [ENNReal.rpow_two] at hJ
  calc evariance (fun a => ∫ w, F (a, w) ∂π) ν
      = eLpNorm (fun a => ∫ w, G a w ∂π) 2 ν ^ 2 := by
        rw [hint.integral_prod_left.1.evariance_eq_eLpNorm_sub_integral_sq, eLpNorm_congr_ae hc]
    _ ≤ (∫⁻ w, eLpNorm (fun a => G a w) 2 ν ∂π) ^ 2 := by
        gcongr
        exact eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hG one_le_two ENNReal.ofNat_ne_top
    _ ≤ π Set.univ * ∫⁻ w, eLpNorm (fun a => G a w) 2 ν ^ 2 ∂π := hJ
    _ = π Set.univ * ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
        rw [lintegral_congr_ae hsec]

omit [SFinite π] in
/-- The two-factor Efron--Stein inequality on the product of an s-finite measure and a probability
measure. The function `F` need only be almost everywhere strongly measurable with respect to the
product measure; when it is not square-integrable, both sides are infinite. -/
theorem evariance_prod_le [IsProbabilityMeasure π] (hF : AEStronglyMeasurable F (ν.prod π)) :
    evariance F (ν.prod π) ≤ ∫⁻ a, evariance (fun w => F (a, w)) π ∂ν +
      ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π := by
  rcases eq_or_ne (ν Set.univ) ∞ with hν | hν
  · -- Under a first factor of infinite mass, almost every section in the first coordinate has
    -- integral zero, hence so does `F`, and the section extended variances in the first
    -- coordinate bound the second moment of `F`.
    rcases eq_or_ne (∫⁻ w, evariance (fun a => F (a, w)) ν ∂π) ∞ with h₂ | h₂
    · simp only [h₂, add_top, le_top]
    have hae : ∀ᵐ w ∂π, ∫ a, F (a, w) ∂ν = 0 := by
      filter_upwards [ae_lt_top' (aemeasurable_evariance_prod_right hF.prod_swap) h₂] with w hw
      exact integral_eq_zero_of_evariance_ne_top hν hw.ne
    have hmean : ∫ p, F p ∂(ν.prod π) = 0 := by
      by_cases hint : Integrable F (ν.prod π)
      · rw [integral_prod_symm _ hint, integral_congr_ae hae, integral_zero]
      · exact integral_undef hint
    calc evariance F (ν.prod π) = ∫⁻ p, ‖F p‖ₑ ^ 2 ∂(ν.prod π) := by
          simp only [evariance, hmean, sub_zero]
      _ = ∫⁻ p, ‖F p.swap‖ₑ ^ 2 ∂(π.prod ν) := (lintegral_prod_swap _).symm
      _ ≤ ∫⁻ w, evariance (fun a => F (a, w)) ν ∂π :=
          lintegral_enorm_sq_prod_le_lintegral_evariance hν
      _ ≤ _ := le_add_self
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hν⟩
  by_cases hL : MemLp F 2 (ν.prod π)
  · rw [evariance_prod_eq hF]
    gcongr
    simpa only [measure_univ, one_mul] using (hL.integrable one_le_two).evariance_integral_prod_le
  rw [evariance_eq_top hF hL, top_le_iff, ENNReal.add_eq_top]
  by_contra h
  exact hL (memLp_two_prod_of_lintegral_evariance_ne_top hF (h ∘ .inl) (h ∘ .inr))

/-- The variance of `f` in coordinate `i`, with the other coordinates frozen at `x`, is a
measurable function of `x`. -/
theorem measurable_evariance_update {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) (i : ι) [SFinite (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable fun x => evariance (fun y => f (Function.update x i y)) (μ i) :=
  measurable_evariance_prod_right (π := μ i)
    (F := fun p : (∀ i, α i) × α i => f (Function.update p.1 i p.2)) (hf.comp measurable_update')

end TauCeti.Probability
