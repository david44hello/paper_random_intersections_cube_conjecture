-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section
noncomputable section
open _root_.MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

/-- We use ordinary real coordinates, with the Euclidean quadratic form written as a sum. -/
abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Frame (n : ℕ) := Space n ≃ₗ[ℝ] Space n
abbrev Density (n : ℕ) := Space n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def cube (n : ℕ) : Set (Space n) := Icc (fun _ => -1) (fun _ => 1)
def dilate (r : ℝ) (K : Set (Space n)) : Set (Space n) := (fun x => r • x) '' K
def vol (K : Set (Space n)) : ℝ := volume.real K
def unif (K : Set (Space n)) : Density n := K.indicator (fun _ => (vol K)⁻¹)

structure Body (K : Set (Space n)) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interiorNonempty : (interior K).Nonempty
  symm : ∀ x ∈ K, -x ∈ K

def parallelotope (K : Set (Space n)) : Prop := ∃ A : Frame n, K = A '' cube n

def logConcave (f : Density n) : Prop :=
  ∀ x y : Space n, ∀ t : ℝ, 0 < t → t < 1 →
    f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

structure EvenLaw (f : Density n) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  even : ∀ x, f (-x) = f x
  usc : UpperSemicontinuous f
  concave : logConcave f
  mass : (∫ x, f x) = 1

def law (f : Density n) : Measure (Space n) := volume.withDensity fun x => ENNReal.ofReal (f x)
def entropy (f : Density n) : ℝ := -(∫ x, f x * Real.log (f x))

/-- Matrix of second moments. For the uniform law on an origin-symmetric convex body
its mean is zero, so this matrix equals the covariance. -/
def cov (f : Density n) : Mat n := Matrix.of fun i j => ∫ x, x i * x j * f x
def gap (f : Density n) : ℝ := 2 * entropy f - n * Real.log 12 - Real.log (cov f).det
def tv (f g : Density n) : ℝ := (∫ x, |f x - g x|) / 2
def distCube (f : Density n) : ℝ := ⨅ A : Frame n, tv f (unif (A '' cube n))

def feasible (K : Set (Space n)) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ A : Frame n, dilate r⁻¹ (cube n) ⊆ A '' K ∧ A '' K ⊆ cube n
def bm (K : Set (Space n)) : ℝ := sInf {r | feasible K r}
def radius (n : ℕ) : ℝ := 1 / (1000000 * (n : ℝ))

def sqNorm (x : Space n) : ℝ := ∑ i, (x i)^2

def BodyBound (c : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ K : Set (Space n), Body K → bm K ≤ 1 + radius n →
    c * distCube (unif K) ≤ gap (unif K) ∧
    12 ^ n * (cov (unif K)).det ≤ vol K ^ 2 ∧
    (vol K ^ 2 = 12 ^ n * (cov (unif K)).det ↔ parallelotope K)

end CubeLocal
