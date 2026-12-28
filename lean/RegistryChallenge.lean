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

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Standalone statements for version 2 of the paper. The library proves
all twelve declarations under the same names. The comparison checks both
the types and the definitions on which they depend. -/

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

def law (f : Density n) : Measure (Space n) := volume.withDensity fun x => ENNReal.ofReal (f x)
def entropy (f : Density n) : ℝ := -(∫ x, f x * Real.log (f x))

/-- Second moment matrix, used here for uniform measures on symmetric bodies. -/
def cov (f : Density n) : Mat n := Matrix.of fun i j => ∫ x, x i * x j * f x

end CubeLocal

open CubeLocal
namespace Midpoint

variable {n : ℕ}

/-- Origin-symmetric bodies have barycenter zero, so the second moment is the covariance. -/
def G (K : Set (Space n)) : ℝ :=
  2 * Real.log (vol K) - (n : ℝ) * Real.log 12 - Real.log (cov (unif K)).det

def uniform (K : Set (Space n)) : Measure (Space n) := law (unif K)

def lens (K : Set (Space n)) (s : Space n) : Set (Space n) :=
  {x | x + s ∈ K ∧ x - s ∈ K}

def mid (pair : Space n × Space n) : Space n := (2 : ℝ)⁻¹ • (pair.1 + pair.2)

def midLaw (K : Set (Space n)) : Measure (Space n) :=
  ((uniform K).prod (uniform K)).map mid

def meanG (K : Set (Space n)) : ℝ := ∫ s, G (lens K s) ∂midLaw K

def deficit (K : Set (Space n)) : ℝ := 2 * G K - meanG K

/-- Allow arbitrary translations when minimizing the volume of an enclosing box. -/
def boxVolume (K : Set (Space n)) : ℝ :=
  sInf {v | ∃ (a : Space n) (T : Frame n),
    let Q := (fun x => a + T x) '' cube n
    K ⊆ Q ∧ v = vol Q}

def relativeLoss (K : Set (Space n)) : ℝ := 1 - vol K / boxVolume K

def corner (hn : 2 ≤ n) (a : ℝ) : Set (Space n) :=
  {x ∈ cube n | |x ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn⟩ +
    x ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hn⟩| ≤ 2 - a}

def minimizer (K : Set (Space n)) : Prop :=
  Body K ∧ ∀ H : Set (Space n), Body H → G K ≤ G H

/-- The empty sequence and finite sequences of interior displacements. -/
inductive Descendant (K : Set (Space n)) : Set (Space n) → Prop
  | start : Descendant K K
  | step {H : Set (Space n)} {s : Space n} :
      Descendant K H → s ∈ interior H → Descendant K (lens H s)

def inDilateClosure (K H : Set (Space n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (L : Set (Space n)) (r : ℝ),
    Descendant K L ∧ 0 < r ∧ Metric.hausdorffDist H (dilate r L) < ε

/-- A field, its density components, and the signed singular measures in the
distributional divergences. All requirements are in Admissible. -/
structure Field (n : ℕ) where
  H : Space n → Mat n
  g : Fin n → Space n → ℝ
  σ : Fin n → SignedMeasure (Space n)

def signedPair (σ : SignedMeasure (Space n)) (φ : Space n → ℝ) : ℝ :=
  (∫ x, φ x ∂σ.toJordanDecomposition.posPart) -
    ∫ x, φ x ∂σ.toJordanDecomposition.negPart

def Admissible (p : Density n) (R : Set (Space n)) (F : Field n) : Prop :=
  (∀ i j, Integrable (fun x => F.H x i j)) ∧
  (∀ x ∉ R, F.H x = 0) ∧
  (∀ᵐ x ∂volume, ∀ i j, i < j → F.H x i j = 0) ∧
  (∀ᵐ x ∂volume, ∀ i, 0 ≤ F.H x i i) ∧
  (∀ᵐ x ∂law p, ∀ i, 0 < F.H x i i) ∧
  ∀ i, Integrable (F.g i) (law p) ∧ (F.σ i).totalVariation.MutuallySingular (law p) ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, ∑ j, F.H x j i * fderiv ℝ φ x (Pi.single j 1)) =
        (∫ x, φ x * F.g i x ∂law p) + signedPair (F.σ i) φ

def columnCost (p : Density n) (F : Field n) (i : Fin n) : ℝ :=
  Real.sqrt 3 * ((∫ z, |F.g i z.1 - F.g i z.2| ∂(law p).prod (law p)) / 2 +
    (F.σ i).totalVariation.real univ)

def logJac (p : Density n) (F : Field n) (x : Space n) : ℝ :=
  Real.log ((p x)⁻¹ • F.H x).det

/-- Only the negative part of log det can have infinite integral. -/
def objective (p : Density n) (F : Field n) : EReal := by
  classical
  exact if Integrable (logJac p F) (law p) then
    ↑((∫ x, logJac p F x ∂law p) - ∑ i, Real.log (columnCost p F i))
    else ⊥

/-- Loss against the coordinate cube in Sections 5 to 12. -/
def loss (K : Set (Space n)) : ℝ := 1 - vol K / 2 ^ n

def L (p : ℝ) : ℝ := if p = 0 then 0 else Real.log (Real.exp 1 / p)

def W (t : ℝ) : ℝ :=
  9 * (t^2 - 1) + 6 * ((1 - t) * Real.log (2 / (1 - t)) +
                          (1 + t) * Real.log (2 / (1 + t)))

def M (K : Set (Space n)) : ℝ :=
  ∫ x in cube n \ K, ∑ i, W (x i) ∂uniform (cube n)

def faceDistance (x : Space n) : ℝ := 1 - ‖x‖

def unconditional (K : Set (Space n)) : Prop :=
  ∀ x ∈ K, ∀ y : Space n, (∀ i, |y i| = |x i|) → y ∈ K

def contacts (K : Set (Space n)) : Prop := ∀ i : Fin n, Pi.single i 1 ∈ K

def variance {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, (f x - ∫ y, f y ∂μ)^2 ∂μ

/-- Half-length evaluated at the remaining coordinates of x. -/
def B (K : Set (Space n)) (i : Fin n) (x : Space n) : ℝ :=
  volume.real {t : ℝ | Function.update x i t ∈ K} / 2

def V (K : Set (Space n)) : ℝ := ∑ i, variance (uniform K) (B K i)

/-- Given s, the endpoints are s + rz and s - rz with z uniform in the cube. -/
def offset (s z : Space n) : Space n := fun i => (1 - |s i|) * z i

def R₁ (K : Set (Space n)) (s : Space n) : ℝ :=
  (uniform (cube n)).real {z | s + offset s z ∈ K}

def R₂ (K : Set (Space n)) (s : Space n) : ℝ :=
  (uniform (cube n)).real {z | s + offset s z ∈ K ∧ s - offset s z ∈ K}

/-- The e-th constraint uses distinct coordinates, listed by idx e. -/
structure Cuts (n m : ℕ) where
  size : Fin m → ℕ
  idx : ∀ e, Fin (size e) ↪ Fin n
  region : ∀ e, Set (Space (size e))

namespace Cuts
variable {m : ℕ}

def excluded (F : Cuts n m) (e : Fin m) : Set (Space n) :=
  {x ∈ cube n | (fun j => x (F.idx e j)) ∉ F.region e}

def fraction (F : Cuts n m) (e : Fin m) : ℝ :=
  (uniform (cube n)).real (F.excluded e)

def body (F : Cuts n m) : Set (Space n) :=
  {x ∈ cube n | ∀ e, (fun j => x (F.idx e j)) ∈ F.region e}

def sparse (F : Cuts n m) (k b : ℕ) : Prop :=
  (∀ e, 0 < F.size e ∧ F.size e ≤ k ∧ Body (F.region e) ∧
    F.region e ⊆ cube (F.size e) ∧ contacts (F.region e)) ∧
  ∀ i : Fin n, {e : Fin m | i ∈ range (F.idx e)}.ncard ≤ b

end Cuts

end Midpoint

namespace Midpoint

/-- Theorem 2.1. Fixed dimension, with sharpness on the two-coordinate cuts. -/
def LocalComparison : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n),
    (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ K : Set (Space n), Body K →
      0 < relativeLoss K → relativeLoss K < ε →
      c * relativeLoss K ^ (3/2 : ℝ) * Real.log (1 / relativeLoss K) ≤ deficit K) ∧
    Tendsto (fun a => deficit (corner hn a) /
      (relativeLoss (corner hn a) ^ (3/2 : ℝ) * Real.log (1 / relativeLoss (corner hn a))))
      (𝓝[>] 0) (𝓝 8) ∧
    Tendsto (fun a => meanG (corner hn a) / G (corner hn a)) (𝓝[>] 0) (𝓝 2)

/-- Theorem 3.1. Both sides depend on the same fixed dimension. -/
def Rigidity : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((∀ K : Set (Space n), Body K → 0 ≤ G K ∧ (G K = 0 ↔ parallelotope K)) ↔
     (∀ K : Set (Space n), minimizer K → 0 ≤ deficit K))

/-- Lemma 3.2. Continuity is in Hausdorff distance throughout the closed interval. -/
def ErosionPath : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Body K →
    ∃ P : Set.Icc (0 : ℝ) 1 → Set (Space n),
      P ⟨0, by simp⟩ = K ∧ parallelotope (P ⟨1, by simp⟩) ∧
      (∀ t, Body (P t) ∧ inDilateClosure K (P t)) ∧
      ∀ t, Tendsto (fun u => Metric.hausdorffDist (P u) (P t)) (𝓝 t) (𝓝 0)

/-- Theorem 4.1. A continuous compactly supported probability density
in the interior of a closed coordinate box. -/
def EntropyDual : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ (p : Density n) (a b : Space n),
    Continuous p → HasCompactSupport p → (∀ x, 0 ≤ p x) → (∫ x, p x) = 1 →
    tsupport p ⊆ interior (Icc a b) →
    (∀ F : Field n, Admissible p (Icc a b) F → ∀ i, 0 < columnCost p F i) ∧
    IsLUB {v : EReal | ∃ F : Field n, Admissible p (Icc a b) F ∧ v = objective p F}
      (↑(entropy p - (n : ℝ) * Real.log (Real.sqrt 12)) : EReal)

/-- Lemma 5.1. The constant depends only on the face dimension. -/
def FaceEstimate : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∃ c : ℝ, 0 < c ∧ ∀ f : Space h → ℝ,
    ConvexOn ℝ (cube h) f → (∃ C, LipschitzOnWith C f (cube h)) →
    (∀ z ∈ cube h, 0 ≤ f z) → f 0 = 0 →
    c * (∫ z, f z * faceDistance z * L (faceDistance z) ∂uniform (cube h)) ≤
      ∫ z, f z * ∑ j, W (z j) ∂uniform (cube h)

/-- Theorem 6.1. Only each local excluded fraction must be small. -/
def SparseBounds : Prop :=
  ∀ k b : ℕ, 0 < k → 0 < b → ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
    ∀ n m : ℕ, 2 ≤ n → ∀ F : Cuts n m, F.sparse k b →
    (∀ e, F.fraction e ≤ ε) →
    c * (∑ e, F.fraction e) ≤ G F.body ∧
    c * (∑ e, F.fraction e ^ (3/2 : ℝ) * L (F.fraction e)) ≤ deficit F.body

/-- Theorem 7.1. Every smaller coefficient fails in each dimension. -/
def SharpVariances : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ K : Set (Space n), Body K → K ⊆ cube n → unconditional K →
      variance (midLaw (cube n)) (R₁ K) ≤ M K / 6 ∧
      variance (midLaw (cube n)) (R₂ K) ≤ 2 * M K / 3) ∧
    (∀ c : ℝ, c < 1/6 → ∃ K : Set (Space n), Body K ∧ K ⊆ cube n ∧ unconditional K ∧
      0 < M K ∧ c * M K < variance (midLaw (cube n)) (R₁ K)) ∧
    (∀ c : ℝ, c < 2/3 → ∃ K : Set (Space n), Body K ∧ K ⊆ cube n ∧ unconditional K ∧
      0 < M K ∧ c * M K < variance (midLaw (cube n)) (R₂ K))

/-- Theorem 8.1. The constants are absolute, also for the improved exponent. -/
def Expansion : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Body K →
    K ⊆ cube n → loss K ≤ 1/2 →
    |deficit K - 2 * M K / (1 - loss K)| ≤ C * loss K ^ (4/3 : ℝ) * L (loss K)^2 ∧
    (unconditional K →
      |deficit K - 2 * M K / (1 - loss K)| ≤ C * loss K ^ (8/5 : ℝ) * L (loss K)^2)

/-- Theorem 9.1. Axis contacts and the smaller polynomial neighborhood. -/
def PolynomialRange : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
    Body K → K ⊆ cube n → unconditional K → contacts K →
    0 < loss K → loss K ≤ c / (n : ℝ)^20 →
    d / (n : ℝ) ^ (3/2 : ℝ) * loss K ^ (3/2 : ℝ) * L (loss K) ≤ deficit K

/-- Theorem 10.1. The inner-box alternative does not need axis contacts. -/
def Mixtures : Prop :=
  ∃ c C c₀ c₁ c₂ c₃ ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < c₁ ∧
    0 < c₂ ∧ 0 < c₃ ∧ 0 < ε ∧ ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
    Body K → K ⊆ cube n → unconditional K →
    (loss K ≤ c₀ → c * V K - C * n * loss K ^ 4 ≤ deficit K) ∧
    (contacts K → 0 < loss K → loss K ≤ c₁ / (n : ℝ)^2 →
      c₂ * V K ≤ deficit K ∧ c₃ * loss K ^ 2 / (n : ℝ)^3 ≤ c₂ * V K ∧
      0 < c₃ * loss K ^ 2 / (n : ℝ)^3) ∧
    (∀ τ : Space n, (∀ j, 0 ≤ τ j ∧ τ j < 1) →
      (∑ j, τ j * L (τ j)) ≤ ε →
      Icc (fun j => -1 + τ j) (fun j => 1 - τ j) ⊆ K → c * V K ≤ deficit K)

/-- Theorem 11.1. Section variance and the range up to a constant divided by n. -/
def Quartiles : Prop :=
  ∃ c₀ c₁ c₂ c₃ c₄ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n),
    Body K → K ⊆ cube n → unconditional K → contacts K → 0 < loss K →
    (loss K ≤ c₀ → c₁ * min (loss K ^ 2 / n) (loss K / (n : ℝ)^2) ≤ V K) ∧
    (loss K ≤ c₂ / n → c₃ * V K ≤ deficit K ∧ c₄ * loss K ^ 2 / n ≤ c₃ * V K)

/-- Theorem 12.1. The tenth-power error bound is independent of contacts. -/
def HigherMomentRange : Prop :=
  ∃ c₀ c₁ C c₂ c₃ c₄ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < C ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), Body K → K ⊆ cube n → unconditional K →
    (loss K ≤ c₀ → c₁ * V K - C * n * loss K ^ 10 ≤ deficit K) ∧
    (contacts K → 0 < loss K → loss K ≤ c₂ / (n : ℝ) ^ (1/3 : ℝ) →
      c₃ * V K ≤ deficit K ∧
      c₄ * min (loss K ^ 2 / n) (loss K / (n : ℝ)^2) ≤ c₃ * V K)

/-- Theorem 2.1. In each fixed dimension n ≥ 2 and for origin-symmetric convex bodies of
sufficiently small positive relative loss, the deficit has a dimension-dependent lower
bound. The limits 8 and 2 hold for the two-coordinate cuts as the depth decreases to
zero through positive values. -/
theorem local_comparison : LocalComparison := by sorry

/-- Theorem 3.1. In each fixed dimension n ≥ 2, the symmetric cube bound including
equality for all origin-symmetric convex bodies is equivalent to nonnegative deficit
at all global minimizers of G on that class. -/
theorem rigidity : Rigidity := by sorry

/-- Lemma 3.2. From any origin-symmetric convex body in dimension n ≥ 2 there is a
Hausdorff-continuous path to a parallelepiped, through bodies in the Hausdorff closure
of positive dilates of descendants generated by interior displacements. -/
theorem erosion_path : ErosionPath := by sorry

/-- Theorem 4.1. In positive dimension, take a continuous nonnegative probability density
with compact support in the interior of a closed coordinate box. All column costs are
positive for the admissible fields, and the entropy identity uses their supremum of
the objective. -/
theorem entropy_dual : EntropyDual := by sorry

/-- Lemma 5.1. In face dimension h ≥ 1, the lower bound holds for nonnegative convex
Lipschitz functions on the cube that vanish at its center. The constant depends only
on h. -/
theorem face_estimate : FaceEstimate := by sorry

/-- Theorem 6.1. For n ≥ 2 and positive bounds k and b on arity and incidence, use
nonempty coordinate sets and origin-symmetric convex bodies in the respective cubes
containing their coordinate unit vectors. Each excluded fraction must be sufficiently
small in terms of k and b alone. -/
theorem sparse_bounds : SparseBounds := by sorry

/-- Theorem 7.1. In each positive dimension, for unconditional convex bodies contained in
the cube, the two variance bounds have sharp coefficients 1/6 and 2/3. Each smaller
coefficient fails for a body with positive M. -/
theorem sharp_variances : SharpVariances := by sorry

/-- Theorem 8.1. For origin-symmetric convex bodies inside the cube in dimension n ≥ 2
with loss at most one half, the expansion has exponent 4/3 in general and 8/5 under
unconditionality. -/
theorem expansion : Expansion := by sorry

/-- Theorem 9.1. In dimension n ≥ 2, for unconditional convex bodies in the cube with
axis contacts and positive loss at most an absolute constant times n⁻²⁰, the
quantitative comparison holds. -/
theorem polynomial_range : PolynomialRange := by sorry

/-- Theorem 10.1. For unconditional convex bodies in the cube in dimension n ≥ 2, the
fourth-power error holds at small loss. The n⁻² range needs axis contacts and positive
loss. The inner-box alternative requires K to contain the
product of the intervals [−1+τⱼ, 1−τⱼ], with 0 ≤ τⱼ < 1 and
the sum of τⱼ log(e/τⱼ) at most an absolute constant. -/
theorem mixtures : Mixtures := by sorry

/-- Theorem 11.1. In dimension n ≥ 2, for unconditional convex bodies in the cube with
axis contacts and positive loss, the variance bound holds at small loss and the
deficit comparison holds up to loss of order 1/n. -/
theorem quartiles : Quartiles := by sorry

/-- Theorem 12.1. In dimension n ≥ 2, for unconditional convex bodies in the cube, the
tenth-power error holds at small loss. With axis contacts the strict comparison holds
for positive loss at most an absolute constant times n^(−1/3). -/
theorem higher_moment_range : HigherMomentRange := by sorry

end Midpoint
