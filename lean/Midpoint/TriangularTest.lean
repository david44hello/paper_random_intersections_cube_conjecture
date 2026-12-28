-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.DriftLog

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
open scoped ENNReal
namespace Midpoint
variable {n : ℕ}

theorem product_integral_bound (f : Fin n → Space n → ℝ)
    (hc : ∀ i, Continuous (f i)) (hp : ∀ i x, 0 < f i x)
    (ht : ∀ i j, i < j → ∀ x t, f i (Function.update x j t) = f i x)
    (hi : ∀ i x, (∫ t, f i (Function.update x i t) ∂Face.marginal) ≤ 1)
    (J : Finset (Fin n)) :
    (∫ x, ∏ i ∈ J, f i x ∂Face.μ n) ≤ 1 := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert i J h ih =>
    have hn : i ∉ J := fun h' => (h i h').false
    let g := fun x => ∏ j ∈ J, f j x
    have hg : Continuous g := continuous_finsetProd _ fun j _ => hc j
    have h₁ : Continuous (fun x => ∏ j ∈ insert i J, f j x) :=
      continuous_finsetProd _ fun j _ => hc j
    have hr := refresh_preserving (μ := Face.marginal) i
    have hs := (hr.integrable_comp h₁.aestronglyMeasurable).mpr (Face.int h₁)
    have he : (∫ x, ∏ j ∈ insert i J, f j x ∂Face.μ n) =
        ∫ x, ∫ t, ∏ j ∈ insert i J, f j (Function.update x i t) ∂Face.marginal ∂Face.μ n :=
      (refresh_integral i h₁.measurable (Face.int h₁)).symm
    rw [he]
    refine le_trans (integral_mono hs.integral_prod_left (Face.int hg) ?_) ih
    intro x
    have ha (t : ℝ) : (∏ j ∈ insert i J, f j (Function.update x i t)) =
        f i (Function.update x i t) * g x := by
      rw [Finset.prod_insert hn]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => ht j i (h j hj) x t)
    change (∫ t, ∏ j ∈ insert i J, f j (Function.update x i t) ∂Face.marginal) ≤ g x
    simp_rw [ha]
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => (hp j x).le) (hi i x)

def trialTerm (A : Mat n) (v : Space n) (i : Fin n) (x : Space n) :=
  (3*(x i)^2 - 3*((A *ᵥ x) i)^2 / v i - Real.log (v i))/10000

theorem trial_cont (A : Mat n) (v : Space n) (i : Fin n) :
    Continuous (trialTerm A v i) := by unfold trialTerm Matrix.mulVec dotProduct; fun_prop

theorem trial_later {A : Mat n} (hA : A.IsLowerTriangular) (v : Space n)
    (i j : Fin n) (h : i < j) (x : Space n) (t : ℝ) :
    trialTerm A v i (Function.update x j t) = trialTerm A v i x := by
  have he : (A *ᵥ Function.update x j t) i = (A *ᵥ x) i := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = j
    · simp [hk,show A i j = 0 from hA h]
    simp [hk]
  rw [trialTerm,trialTerm,he,Function.update_of_ne h.ne]

theorem trial_line {A : Mat n} (hd : ∀ i, A i i = 1) (v : Space n)
    (i : Fin n) (x : Space n) (t : ℝ) :
    trialTerm A v i (Function.update x i t) =
      tiltExp (x i - (A *ᵥ x) i) (v i) t := by
  have he : Function.update x i t = x + Pi.single i (t - x i) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hf : (A *ᵥ Function.update x i t) i = t - (x i - (A *ᵥ x) i) := by
    rw [he,mulVec_add,Pi.add_apply,mulVec_single]
    simp [hd]
    ring
  rw [trialTerm,Function.update_self,hf]
  rfl

def ScalarTest : Prop := ∀ b v : ℝ, 0 < v →
  (∫ x in Icc (-1:ℝ) 1, Real.exp (tiltExp b v x)) ≤ 2

theorem trial_product (h : ScalarTest) {A : Mat n} (hA : A.IsLowerTriangular)
    (hd : ∀ i, A i i = 1) {v : Space n} (hv : ∀ i, 0 < v i) :
    (∫ x, Real.exp (∑ i, trialTerm A v i x) ∂Face.μ n) ≤ 1 := by
  simp_rw [Real.exp_sum]
  refine product_integral_bound (fun i x => Real.exp (trialTerm A v i x))
    (fun i => (trial_cont _ _ i).rexp) (fun _ _ => Real.exp_pos _)
    (fun i j hij x t => congrArg Real.exp (trial_later hA v i j hij x t)) ?_ _
  intro i x
  simp_rw [trial_line hd]
  rw [Face.marginal,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofNat,smul_eq_mul]
  linarith [h (x i - (A *ᵥ x) i) (v i) (hv i)]

end Midpoint
