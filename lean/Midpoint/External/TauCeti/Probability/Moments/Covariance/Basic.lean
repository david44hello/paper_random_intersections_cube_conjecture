/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import Mathlib.Probability.Moments.Covariance

/-!
# Covariances and covariance matrices

Covariance is unchanged by almost-everywhere changes to either observable. For integrable
observables with integrable product, for instance two square-integrable ones, under a finite
measure of mass `m` it is `∫ XY + (m - 2) (∫ X) (∫ Y)`, which for a probability measure is
Mathlib's `covariance_eq_sub`. This file also packages the coordinate
covariances of a measure on a finite-dimensional Euclidean space as a matrix and connects that
matrix to Mathlib's basis-free `covarianceBilin`.

The `MemLp id 2 μ` hypothesis in the comparison theorem is essential. Mathlib deliberately sets
`covarianceBilin μ` to zero when this hypothesis fails, whereas its scalar `covariance` is
totalized coordinate by coordinate.

## Main results

* `TauCeti.inner_toLp_sub_integral` identifies the `L²` inner product of centred observables
  with their covariance.
* `TauCeti.covariance_sub_sub_sum_mul_right` expands covariance with a finite affine
  combination.
* `TauCeti.variance_inner_eq_inner_integral_rankOne` expresses the variance of a projection as
  the quadratic form of an integrated centered rank-one operator.
* `TauCeti.covMatrix` is the matrix of coordinate covariances of a measure.
* `TauCeti.covarianceBilin_eq_covMatrix` identifies the matrix and bilinear-form views of
  covariance when the measure has a finite second moment.
* `TauCeti.posSemidef_covMatrix` and `TauCeti.posSemidef_covMatrix_map` prove that covariance
  matrices of finite measures and laws of random vectors are positive semidefinite under the same
  moment hypotheses.
* `TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix` computes the mean
  of a quadratic form of the centred variable as a trace against the covariance matrix.
* `TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map` is the same
  identity for a square-integrable random vector and the covariance matrix of its law.
* `TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix` decomposes the
  second moment about a point into the squared distance from the mean to that point and the trace
  of the covariance matrix.
* `TauCeti.covMatrix_map_smul_const` computes the rank-one covariance matrix of a pushforward
  along scalar multiplication `u ↦ u • v`.
* `TauCeti.covariance_inner_eq_inner_covMatrix` and `TauCeti.variance_inner_eq_inner_covMatrix`
  (together with their `map` forms) express directional scalar covariances and variances as
  quadratic forms of `covMatrix`.
* `TauCeti.covarianceBilin_eq_smul_innerSL` shows that a law invariant under every linear
  isometry has covariance equal to its second moment divided by the dimension, times the inner
  product.
-/

public section

noncomputable section

open _root_.MeasureTheory ProbabilityTheory

open scoped RealInnerProductSpace

namespace TauCeti

/-- Mathlib's covariance of two integrable observables with integrable product under a finite
measure, expanded in terms of the total mass: it is the integral of the product plus the mass
minus `2`, times the product of the integrals. This covers two square-integrable observables, and
an integrable observable paired with an essentially bounded one. For a probability measure this is
`covariance_eq_sub`. -/
theorem covariance_eq_integral_mul_add {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {X Y : Ω → ℝ} (hX : Integrable X ν) (hY : Integrable Y ν)
    (hXY : Integrable (X * Y) ν) :
    covariance X Y ν = ν[X * Y] + (ν.real Set.univ - 2) * (ν[X] * ν[Y]) := by
  have hXY' : Integrable (fun ω ↦ X ω * Y ω) ν := hXY
  have hXc : Integrable (fun ω ↦ X ω * ν[Y]) ν := hX.mul_const _
  have hcY : Integrable (fun ω ↦ ν[X] * Y ω) ν := hY.const_mul _
  have hc : Integrable (fun _ ↦ ν[X] * ν[Y]) ν := integrable_const _
  have hl : Integrable (fun ω ↦ X ω * Y ω - X ω * ν[Y]) ν := hXY'.sub hXc
  have hr : Integrable (fun ω ↦ ν[X] * Y ω - ν[X] * ν[Y]) ν := hcY.sub hc
  simp_rw [covariance, sub_mul, mul_sub]
  rw [integral_sub hl hr, integral_sub hXY' hXc, integral_sub hcY hc]
  simp_rw [integral_mul_const, integral_const_mul, integral_const, smul_eq_mul]
  simp only [Pi.mul_apply]
  ring

variable {ι : Type*}

end TauCeti
