-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Fibers
public import Midpoint.Basis
public import Midpoint.Limits

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix
open scoped ENNReal
namespace Midpoint
variable {n : ℕ} {K : Set (Space n)}

/-- First-order integrand on the entire missing set. -/
def score (x : Space n) : ℝ := 3 * sqNorm x - (n + 2 : ℝ)

def firstOrder (K : Set (Space n)) : ℝ :=
  ∫ x in cube n \ K, score x ∂Face.μ n

@[fun_prop] theorem score_cont : Continuous (score (n := n)) := by
  unfold score sqNorm
  fun_prop

theorem sqNorm_le {x : Space n} (hx : x ∈ cube n) : sqNorm x ≤ n := by
  have h (i : Fin n) : x i ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (cube_mem.mp hx i) 2
  simpa [sqNorm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem score_bound {x : Space n} (hx : x ∈ cube n) :
    |score x| ≤ 4 * (n+1:ℝ) := by
  have h : 0 ≤ sqNorm x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold score
  exact abs_le.mpr ⟨by linarith,by linarith [sqNorm_le hx]⟩

theorem mass_hole (hK : Body K) (hq : K ⊆ cube n) :
    (Face.μ n).real (cube n \ K) = loss K := by
  have h : (Face.μ n).real (cube n) = 1 := by
    rw [cube_measureReal (cube_body n).compact.measurableSet,inter_self,cube_vol,
      div_self (by positivity)]
  rw [measureReal_sdiff hq hK.compact.measurableSet,h,mass_loss hK hq,sub_sub_cancel]

theorem integral_cube_restrict {A : Set (Space n)} (hA : MeasurableSet A) (hs : A ⊆ cube n)
    (f : Space n → ℝ) : (∫ x in A, f x ∂Face.μ n) = (∫ x in A, f x) / 2^n := by
  rw [← uniform_cube_eq, uniform_restrict (cube_body n),Measure.restrict_smul,
    Measure.restrict_restrict hA,inter_eq_left.mpr hs,integral_smul_measure,ENNReal.toReal_inv]
  change (vol (cube n))⁻¹ * _ = _
  rw [cube_vol,div_eq_inv_mul]

theorem firstOrder_bound (hK : Body K) (hq : K ⊆ cube n) :
    |firstOrder K| ≤ 4*(n+1:ℝ)*loss K := by
  rw [firstOrder,← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (μ := (Face.μ n).restrict (cube n \ K))
    (f := score) (C := 4*(n+1:ℝ)) (by
      filter_upwards [(Face.ae_cube n).filter_mono ae_restrict_le]
        with x hx
      exact score_bound hx)
  rw [← mass_hole hK hq]
  simpa [Measure.real] using hh

def scaledEig (hK : Body K) (i : Fin n) : ℝ :=
  3 * (1-loss K) * (RadialGap.cov_posDef hK).1.eigenvalues i

theorem scaledEig_pos (hK : Body K) (i : Fin n) : 0 < scaledEig hK i :=
  mul_pos (mul_pos (by norm_num) (sub_pos.mpr (loss_lt_one hK)))
    ((RadialGap.cov_posDef hK).eigenvalues_pos i)

theorem cov_control (hK : Body K) (hq : K ⊆ cube n) (v : Space n) :
    3 * (1-loss K) * (v ⬝ᵥ (cov (unif K) *ᵥ v)) ≤ v ⬝ᵥ v := by
  let f := fun x : Space n => (v ⬝ᵥ x)*(x ⬝ᵥ v)
  have hi : IntegrableOn f (cube n) :=
    (show Continuous f by unfold f dotProduct; fun_prop).continuousOn.integrableOn_compact
      (cube_body n).compact
  have h₀ : ∀ x, 0 ≤ f x := fun x => by
    unfold f
    rw [dotProduct_comm (w := v),← sq]
    exact sq_nonneg _
  have h := setIntegral_mono_set hi (ae_of_all _ h₀) (s := K) (ae_of_all _ fun _ hx => hq hx)
  have he := RadialGap.cov_bilinear (cube_body n) v v
  rw [cov_cube,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,cube_vol] at he
  rw [RadialGap.cov_bilinear hK,loss,sub_sub_cancel]
  calc
    _ = 3 * ((∫ x in K, f x) / 2^n) := by
      have hp := hK.vol_pos
      unfold f
      field_simp
    _ ≤ 3 * ((∫ x in cube n, f x) / 2^n) := by gcongr
    _ = _ := by unfold f; rw [← he]; ring

theorem scaledEig_le (hK : Body K) (hq : K ⊆ cube n) (i : Fin n) :
    scaledEig hK i ≤ 1 := by
  let h := (RadialGap.cov_posDef hK).1
  let v : Space n := h.eigenvectorBasis i
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  have hp : 0 < v ⬝ᵥ v := by
    have hh : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne hh (Ne.symm (fun h => hv (dotProduct_self_eq_zero.mp h)))
  have he : cov (unif K) *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  have h₁ := cov_control hK hq v
  rw [he,dotProduct_smul,smul_eq_mul,← mul_assoc] at h₁
  exact (mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul])

theorem scaled_sum (hK : Body K) :
    ∑ i, scaledEig hK i = 3 * ((∫ x in K, sqNorm x) / 2^n) := by
  have he : (cov (unif K)).trace = ∑ i, (RadialGap.cov_posDef hK).1.eigenvalues i := by
    simpa using (RadialGap.cov_posDef hK).1.trace_eq_sum_eigenvalues
  unfold scaledEig
  rw [← Finset.mul_sum,← he,RadialGap.cov_trace hK,loss,sub_sub_cancel]
  have hp := hK.vol_pos
  field_simp

theorem lost_trace (hK : Body K) (hq : K ⊆ cube n) :
    (∑ i, (1 - scaledEig hK i)) =
      3 * (∫ x in cube n \ K, sqNorm x ∂Face.μ n) := by
  have hi : Integrable (sqNorm (n := n)) (Face.μ n) := Face.int (by unfold sqNorm; fun_prop)
  have hc : 3 * ((∫ x in cube n, sqNorm x) / 2^n) = n := by
    rw [← cube_vol,← RadialGap.cov_trace (cube_body n),cov_cube,trace_smul,trace_one]
    simp
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,scaled_sum hK,
    setIntegral_sdiff hK.compact.measurableSet hi.integrableOn hq,
    integral_cube_restrict (cube_body n).compact.measurableSet Subset.rfl,
    integral_cube_restrict hK.compact.measurableSet hq]
  linarith

theorem trace_bound (hK : Body K) (hq : K ⊆ cube n) :
    ∑ i, (1 - scaledEig hK i) ≤ 3 * n * loss K := by
  have hi : Integrable (sqNorm (n := n)) (Face.μ n) := Face.int (by unfold sqNorm; fun_prop)
  have h := setIntegral_mono_on (s := cube n \ K) hi.integrableOn
    (integrable_const (n:ℝ)) ((cube_body n).compact.measurableSet.diff hK.compact.measurableSet)
    (fun _ hx => sqNorm_le hx.1)
  rw [setIntegral_const,smul_eq_mul,mass_hole hK hq] at h
  rw [lost_trace hK hq]
  linarith

theorem firstOrder_formula (hK : Body K) (hq : K ⊆ cube n) :
    firstOrder K = ∑ i, (1 - scaledEig hK i) - (n+2:ℝ)*loss K := by
  have hi : Integrable (sqNorm (n := n)) (Face.μ n) := Face.int (by unfold sqNorm; fun_prop)
  unfold firstOrder score
  rw [integral_sub (hi.restrict.const_mul 3) (integrable_const _),
    integral_const_mul,setIntegral_const,smul_eq_mul,mass_hole hK hq,lost_trace hK hq]
  ring

theorem G_formula (hK : Body K) :
    G K = (n+2:ℝ)*Real.log (1-loss K) - ∑ i, Real.log (scaledEig hK i) := by
  let eig := (RadialGap.cov_posDef hK).1.eigenvalues
  have he : (cov (unif K)).det = ∏ i, eig i := by
    simpa [eig] using (RadialGap.cov_posDef hK).1.det_eq_prod_eigenvalues
  have hd := sub_pos.mpr (loss_lt_one hK)
  have hp : ∀ i, 0 < eig i := (RadialGap.cov_posDef hK).eigenvalues_pos
  have hl : Real.log (1-loss K) = Real.log (vol K) - n * Real.log 2 := by
    rw [loss,sub_sub_cancel,Real.log_div hK.vol_pos.ne' (by positivity),Real.log_pow]
  have hlog (i : Fin n) : Real.log (scaledEig hK i) =
      Real.log 3 + Real.log (1-loss K) + Real.log (eig i) := by
    change Real.log (3*(1-loss K)*eig i) = _
    rw [Real.log_mul (by positivity) (hp i).ne',Real.log_mul (by norm_num) hd.ne']
  have h₁₂ : Real.log (12:ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  simp_rw [hlog]
  rw [G,he,Real.log_prod (fun i _ => (hp i).ne'),Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h₁₂,hl]
  ring

theorem log_distance {x : ℝ} (h : 1/2 ≤ x) (h' : x ≤ 1) :
    |Real.log x + (1-x)| ≤ (1-x)^2 := by
  have hp : 0 < x := by linarith
  rw [abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hp] :
    Real.log x + (1-x) ≤ 0)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*x)).mp
  nlinarith [log_small_quadratic hp h',
    mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sq_nonneg (1-x))]

theorem small_linearization (hK : Body K) (hq : K ⊆ cube n)
    (hp : 6 * (n+1:ℝ) * loss K ≤ 1) :
    |G K - firstOrder K| ≤ ((n+2:ℝ)+(3*n)^2) * loss K ^ 2 := by
  let f := fun i => 1 - scaledEig hK i
  have h₀ (i : Fin n) : 0 ≤ f i := sub_nonneg.mpr (scaledEig_le hK hq i)
  have h₁ : ∑ i, f i ≤ 3 * n * loss K := trace_bound hK hq
  have h₂ (i : Fin n) : f i ≤ 3 * n * loss K :=
    (Finset.single_le_sum (f := f) (fun j _ => h₀ j) (Finset.mem_univ i)).trans h₁
  have hl := loss_nonneg hq
  have hs : |∑ i, (Real.log (scaledEig hK i) + (1-scaledEig hK i))| ≤ (3*n*loss K)^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sq]
    refine le_trans (b := ∑ i, 3*n*loss K*f i) (Finset.sum_le_sum fun i _ => ?_) ?_
    · have low : 1/2 ≤ scaledEig hK i := by
        have h := h₂ i
        unfold f at h
        linarith
      exact (log_distance low (scaledEig_le hK hq i)).trans
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (h₂ i) (h₀ i))
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hl' := log_distance (x := 1-loss K)
    (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hl]) (sub_le_self 1 hl)
  rw [sub_sub_cancel] at hl'
  have he : G K - firstOrder K = (n+2:ℝ) * (Real.log (1-loss K) + loss K)
      - ∑ i, (Real.log (scaledEig hK i) + (1-scaledEig hK i)) := by
    rw [G_formula hK,firstOrder_formula hK hq,Finset.sum_add_distrib]
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n+2:ℝ))]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (n+2:ℝ))) hs).trans_eq
    (by ring)

theorem uniform_linearization (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Space n), Body K → K ⊆ cube n →
      |G K - firstOrder K| ≤ C * loss K ^ 2 := by
  obtain ⟨C,hC⟩ := (extreme_G hn (normalization n) (G_continuity n)).2
  let R := (|C| + 4*(n+1:ℝ)) * (6*(n+1:ℝ))^2
  refine ⟨max ((n+2:ℝ)+(3*n)^2) R,lt_max_of_lt_left (by positivity),?_⟩
  intro K hK hq
  by_cases hp : 6 * (n+1:ℝ) * loss K ≤ 1
  · exact (small_linearization hK hq hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hg : |G K| ≤ |C| := (hC K hK).trans (le_abs_self C)
  have hf := (firstOrder_bound hK hq).trans
    (mul_le_of_le_one_right (by positivity) (loss_lt_one hK).le)
  refine (abs_sub _ _).trans ((add_le_add hg hf).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  unfold R
  rw [mul_assoc,← mul_pow]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))

end Midpoint
