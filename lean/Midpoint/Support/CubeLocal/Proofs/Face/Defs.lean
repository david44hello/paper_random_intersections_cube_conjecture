-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

/-- Uniform probability on one free coordinate. -/
def marginal : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1) 1)

/-- Product uniform probability on the face in free coordinates. -/
def μ (n : ℕ) : Measure (Space n) := Measure.pi fun _ => marginal

def W (x : Space n) (i : Fin n) : ℝ := 1 - x i ^ 2
def D (x : Space n) : ℝ := 3 * sqNorm x - n
def L (f : Density n) : ℝ := ∫ x, D x * f x ∂μ n

def e (i : Fin n) : Space n := Pi.single i 1
def grad (f : Density n) (x : Space n) (i : Fin n) : ℝ := fderiv ℝ f x (e i)
def β (f : Density n) (i : Fin n) : ℝ :=
  15 / 8 * ∫ x, W x i ^ 2 * grad f x i ∂μ n

/-- Euclidean length, as opposed to the sup norm of the ambient space. -/
def len (v : Space n) : ℝ := Real.sqrt (sqNorm v)
def weighted (x v : Space n) : Space n := fun i => W x i * v i
def residual (f : Density n) (x : Space n) : Space n := weighted x (grad f x - β f)
def error (f : Density n) (x : Space n) : ℝ :=
  f x - (∫ z, f z ∂μ n) - ∑ i, β f i * x i

def Osc (f : Density n) (δ : ℝ) : Prop :=
  ∀ x ∈ cube n, ∀ y ∈ cube n, f y - f x ≤ δ

def H (f : Density n) (x : Space n) (i j : Fin n) : ℝ :=
  W x i * grad (fun z => grad f z i) x j * W x j
def trH (f : Density n) (x : Space n) : ℝ := ∑ i, H f x i i

/-- The three estimates of Lemma 3.1, with the absolute constant evaluated. -/
structure Estimates (f : Density n) (δ : ℝ) : Prop where
  nonneg : 0 ≤ L f
  grad_sq : (∫ x, sqNorm (residual f x) ∂μ n) ≤ 380 * δ * L f
  value_sq : (∫ x, error f x ^ 2 ∂μ n) ≤ 1520 * δ * L f
  first : (∫ x, len (residual f x) ∂μ n) + (∫ x, |error f x| ∂μ n)
    ≤ 12375000 * L f

end Face
end CubeLocal
