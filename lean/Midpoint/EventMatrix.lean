-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.TriangularTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
namespace Midpoint

variable {n : ℕ} {A : Set (Space n)}

def eventMatrix (A : Set (Space n)) : Mat n :=
  Matrix.of fun i j =>
    (3 / (Face.μ n).real A) * ∫ x in A, x i*x j ∂Face.μ n

def deltaMatrix (M : Mat n) : ℝ := M.trace - n - Real.log M.det

theorem event_quadratic (A : Set (Space n)) (v : Space n) :
    v ⬝ᵥ (eventMatrix A *ᵥ v) =
      (3 / (Face.μ n).real A) * ∫ x in A, (v ⬝ᵥ x)^2 ∂Face.μ n := by
  have hi (i j : Fin n) : IntegrableOn
      (fun x : Space n => v i * x i * (v j*x j)) A (Face.μ n) :=
    (Face.int (by fun_prop)).integrableOn
  simp only [eventMatrix,Matrix.of_apply,mulVec,dotProduct,sq]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [show ∀ x : Space n, v i * x i * (v j * x j) = v i * (x i * x j) * v j by
    intro x; ring]
  rw [integral_mul_const,integral_const_mul]
  ring

theorem null_projection {v : Space n} (hv : v ≠ 0) :
    ∀ᵐ x ∂Face.μ n, v ⬝ᵥ x ≠ 0 := by
  let L : Space n →ₗ[ℝ] ℝ := {
    toFun := fun x => v ⬝ᵥ x
    map_add' := fun x y => dotProduct_add _ _ _
    map_smul' := fun r x => dotProduct_smul _ _ _ }
  have hk : LinearMap.ker L ≠ ⊤ := by
    intro he
    have h : v ∈ LinearMap.ker L := he.symm ▸ Submodule.mem_top
    exact hv (dotProduct_self_eq_zero.mp (LinearMap.mem_ker.mp h))
  have he : ∀ᵐ x ∂volume, v ⬝ᵥ x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact Measure.addHaar_submodule _ _ hk
  rw [Face.μ_eq]
  exact (ae_restrict_of_ae he).filter_mono (Measure.ae_smul_measure_le _)

theorem event_pos (hp : 0 < (Face.μ n).real A) : (eventMatrix A).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [eventMatrix,conjTranspose_apply,star_trivial,Matrix.of_apply]
    simp_rw [mul_comm]
  · intro v hv
    rw [star_trivial,event_quadratic]
    refine mul_pos (by positivity) ?_
    have hi : IntegrableOn (fun x : Space n => (v ⬝ᵥ x)^2) A (Face.μ n) :=
      (Face.int (by unfold dotProduct; fun_prop)).integrableOn
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) ?_
    intro h
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hi).mp h.symm
    have hf : ∀ᵐ _ ∂(Face.μ n).restrict A, False := by
      filter_upwards [hz,ae_restrict_of_ae (null_projection hv)] with x hx hne
      exact (sq_pos_of_ne_zero hne).ne' hx
    rw [ae_iff] at hf
    simp at hf
    simp [Measure.real,hf] at hp

theorem event_trace (A : Set (Space n)) :
    (eventMatrix A).trace = (3/(Face.μ n).real A) * ∫ x in A, sqNorm x ∂Face.μ n := by
  unfold sqNorm
  rw [integral_finsetSum _ (fun i _ => (Face.int (by fun_prop)).integrableOn),Finset.mul_sum]
  simp [eventMatrix,trace,sq]

theorem row_expense {B : Mat n} {v : Space n} (hv : ∀ i, 0 < v i)
    (hp : 0 < (Face.μ n).real A)
    (he : B * eventMatrix A * B.transpose = Matrix.diagonal v) (i : Fin n) :
    (∫ x in A, 3*((B *ᵥ x) i)^2 / v i ∂Face.μ n) = (Face.μ n).real A := by
  have hh := congrArg (fun M : Mat n => M i i) he
  have he' : B i ⬝ᵥ (eventMatrix A *ᵥ B i) = v i := by
    rw [dotProduct_mulVec]
    simpa [Matrix.mul_apply,dotProduct,vecMul] using hh
  rw [event_quadratic] at he'
  rw [integral_div,integral_const_mul]
  change 3 * (∫ x in A, (B i ⬝ᵥ x)^2 ∂Face.μ n) / v i = _
  rw [div_eq_iff (hv i).ne']
  field_simp at he'
  linarith

theorem trial_integral {B : Mat n} {v : Space n} (hv : ∀ i, 0 < v i)
    (hp : 0 < (Face.μ n).real A)
    (he : B * eventMatrix A * B.transpose = Matrix.diagonal v)
    (hd : (eventMatrix A).det = ∏ i, v i) :
    (∫ x in A, ∑ i, trialTerm B v i x ∂Face.μ n) =
      (Face.μ n).real A * deltaMatrix (eventMatrix A) / 10000 := by
  have ht (i : Fin n) : (∫ x in A, trialTerm B v i x ∂Face.μ n) =
      (Face.μ n).real A * ((eventMatrix A) i i - 1 - Real.log (v i))/10000 := by
    have h₁ : Integrable (fun x : Space n => 3*(x i)^2) ((Face.μ n).restrict A) :=
      (Face.int (by fun_prop)).integrableOn
    have h₂ : Integrable (fun x : Space n => 3*((B *ᵥ x) i)^2 / v i) ((Face.μ n).restrict A) :=
      (Face.int (by unfold mulVec dotProduct; fun_prop)).integrableOn
    unfold trialTerm
    rw [integral_div,integral_sub (f := fun x => 3*(x i)^2 - 3*((B *ᵥ x) i)^2 / v i)
      (h₁.sub h₂) (integrable_const _),integral_sub h₁ h₂,row_expense hv hp he,
      integral_const_mul,setIntegral_const,smul_eq_mul,eventMatrix,Matrix.of_apply]
    simp only [sq]
    field_simp
  rw [integral_finsetSum _ (fun i _ => (Face.int (trial_cont B v i)).integrableOn)]
  simp_rw [ht]
  rw [← Finset.sum_div,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,deltaMatrix,
    hd,Real.log_prod (fun i _ => (hv i).ne')]
  rfl

theorem event_delta_bound (h : ScalarTest) (hA : MeasurableSet A) (hp : 0 < (Face.μ n).real A)
    {B : Mat n} (hB : B.IsLowerTriangular) (h₁ : ∀ i, B i i = 1)
    {v : Space n} (hv : ∀ i, 0 < v i)
    (he : B * eventMatrix A * B.transpose = Matrix.diagonal v)
    (hd : (eventMatrix A).det = ∏ i, v i) :
    deltaMatrix (eventMatrix A) ≤ 10000 * Real.log (1/(Face.μ n).real A) := by
  have hc : Continuous (fun x => ∑ i, trialTerm B v i x) :=
    continuous_finsetSum _ (fun i _ => trial_cont B v i)
  have hl : Integrable (fun x => Real.log (Real.exp (∑ i, trialTerm B v i x))) (Face.μ n) := by
    simp_rw [Real.log_exp]; exact Face.int hc
  have ht := test_density hA hp (Face.int hc.rexp) (fun _ => Real.exp_pos _)
    (trial_product h hB h₁ hv) hl
  simp_rw [Real.log_exp] at ht
  rw [trial_integral hv hp he hd] at ht
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

end Midpoint
