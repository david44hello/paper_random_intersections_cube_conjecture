-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Median
public import Midpoint.Support.CubeLocal.Proofs.Face.Trace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

def γ : ℝ := 1/1000
def a (x : Space n) (i : Fin n) : ℝ := min 1 (1000 * W x i)
@[fun_prop] theorem ca (i : Fin n) : Continuous fun x => a x i := by unfold a; fun_prop

/-- Line in direction of the jth hyperbolic coordinate, to first order at zero. -/
def line (x : Space n) (j : Fin n) := ray x (W x j • e j)
@[simp] theorem line_zero (x : Space n) (j : Fin n) : line x j 0 = x := by simp [line,ray]

def Part (F : Space n → ℝ) (x : Space n) (j : Fin n) (b : ℝ) : Prop :=
  HasDerivAt (fun t => F (line x j t)) b 0

def Regular (x : Space n) : Prop := x ∈ cube n ∧ ∀ j, 0 < W x j ∧ W x j ≠ γ

/-- Product L¹ inequality in z coordinates. G majorizes the weighted length
of the derivatives. The finitely many coordinate cuts allow clipping. -/
def Cheeger (w : Space n → ℝ) (K : ℝ) : Prop :=
  ∀ F G : Space n → ℝ, Continuous F → Continuous G → Center w F →
    (∀ x, Regular x → ∃ d : Space n, (∀ j, Part F x j (d j)) ∧ w x * len d ≤ G x) →
    (∫ x, w x * |F x| ∂μ n) ≤ K * ∫ x, G x ∂μ n

def CheegerBase (n : ℕ) := Cheeger (n := n) (fun _ => 1) 5
def CheegerSquare (n : ℕ) := ∀ i : Fin n, Cheeger (fun x => W x i ^ 2) 5
def CheegerClip (n : ℕ) := ∀ i : Fin n, Cheeger (fun x => a x i ^ 2) 10

def Variance (n : ℕ) : Prop :=
  ∀ F : Space n → ℝ, ContDiff ℝ 1 F →
    (∫ x, (F x - ∫ z, F z ∂μ n)^2 ∂μ n) ≤ 4 * ∫ x, sqNorm (weighted x (grad F x)) ∂μ n

theorem part_grad {F : Space n → ℝ} (h : Differentiable ℝ F) (x : Space n) (i : Fin n) :
    Part F x i (W x i * grad F x i) := by
  have hd := along (f := F) (x := x) (d := W x i • e i) (t := 0) (h _)
  change HasDerivAt (fun u => F (line x i u)) (fderiv ℝ F (line x i 0) (W x i • e i)) 0 at hd
  rw [line_zero, map_smul, smul_eq_mul] at hd
  exact hd

def v (f : Space n → ℝ) (m x : Space n) (i : Fin n) := grad f x i - m i
def U (f : Space n → ℝ) (x : Space n) (i j : Fin n) :=
  W x j * grad (fun z => grad f z i) x j

variable {f : Space n → ℝ}

theorem Smooth.cv_i (h : Smooth f) (m : Space n) (i : Fin n) :
    Continuous fun x => v f m x i := (h.cgrad i).sub continuous_const

theorem Smooth.cU (h : Smooth f) (i j : Fin n) :
    Continuous fun x => U f x i j := by
  have hg : ContDiff ℝ 1 (fun z => grad f z i) := h.c1.clm_apply contDiff_const
  exact (cont_W j).mul ((contDiff_one_iff_fderiv.mp hg).2.clm_apply continuous_const)

theorem Smooth.dv (h : Smooth f) (m x : Space n) (i j : Fin n) :
    Part (fun z => v f m z i) x j (U f x i j) :=
  (show HasDerivAt _ _ _ from part_grad (h.dgrad i) x j).sub_const (m i)

theorem Smooth.dsigned (h : Smooth f) (m x : Space n) (i j : Fin n) :
    Part (fun z => signedSq (v f m z i)) x j (2 * |v f m x i| * U f x i j) := by
  have hv := h.dv m x i j
  unfold Part at *
  simpa only [line_zero, Function.comp_def] using!
    (dsignedSq (v f m (line x j 0) i)).comp 0 hv

theorem H_U (f : Space n → ℝ) (x : Space n) (i : Fin n) :
    H f x i = fun j => W x i * U f x i j := by
  ext j; unfold H U; ring

end Face
end CubeLocal
