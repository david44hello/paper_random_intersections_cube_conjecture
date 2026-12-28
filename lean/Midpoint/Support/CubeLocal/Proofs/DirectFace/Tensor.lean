-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Slices

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

theorem cauchy (a b p q : ℝ) : a*p + c^2*b*q ≤ combine a b * combine p q := by
  apply le_of_sq_le_sq _ (mul_nonneg (combine_nn _ _) (combine_nn _ _))
  rw [mul_pow, combine_sq,combine_sq]
  linarith only [sq_nonneg (c*(a*q-b*p))]

/-- A one-sided integral Minkowski estimate. A is a lower bound for
the first component of the barycenter. -/
theorem minkowski {p q R : Space n → ℝ} {A : ℝ}
    (hp : Integrable p (μ n)) (hq : Integrable q (μ n)) (hr : Integrable R (μ n))
    (h : ∀ z, combine (p z) (q z) ≤ R z)
    (hA : 0 ≤ A) (hle : A ≤ ∫ z, p z ∂μ n) :
    combine A (∫ z, q z ∂μ n) ≤ ∫ z, R z ∂μ n := by
  let B := ∫ z, q z ∂μ n
  by_cases he : combine A B = 0
  · exact he.le.trans (integral_nonneg fun z => (combine_nn _ _).trans (h z))
  have hh := integral_mono (μ := μ n) (f := fun z => A*p z + c^2*B*q z)
    (g := fun z => combine A B * R z) ((hp.const_mul _).add (hq.const_mul _))
    (hr.const_mul _) (fun z => (cauchy _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (h z) (combine_nn _ _)))
  rw [integral_add (hp.const_mul _) (hq.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at hh
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (combine_nn _ _) (Ne.symm he))
  change combine A B * combine A B ≤ _
  rw [← sq,combine_sq]
  unfold B at *
  linarith [mul_le_mul_of_nonneg_left hle hA]

variable {s : Finset ℝ} {f : Space (n+1) → ℝ}

theorem first_line (t : ℝ) (z : Space n) (u : ℝ) :
    line (join t z) 0 u = join (t+u*(1-t^2)) z := by
  ext j
  cases j using Fin.cases <;> simp [join,line,ray,W,e]

theorem first_fiber (hc : Continuous f) (hd : Diff s f)
    {z : Space n} (hz : Free s z) (hi : Integrable (fun t => flux f t z) marginal) :
    Fiber s (fun t => f (join t z) - f (join 0 z)) (fun t => flux f t z) := by
  refine ⟨(hc.comp (cjoin.comp (continuous_id.prodMk continuous_const))).sub continuous_const,
    sub_self _,hi,?_⟩
  intro t ht hn
  have hw : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have h := hd _ (join_free ⟨abs_lt.mpr ht, hn⟩ hz) 0
  unfold Part at h
  simp only [first_line] at h
  have hv : HasDerivAt (fun u => f (join (t+u*(1-t^2)) z)) (d f (join t z) 0)
      ((t-t)/(1-t^2)) := by rw [sub_self,zero_div];exact h
  have hg : HasDerivAt (fun u => f (join u z)) (d f (join t z) 0 * (1/(1-t^2))) t := by
    simpa only [Function.comp_def,div_mul_cancel₀ _ hw.ne',add_sub_cancel] using!
      hv.comp t (((hasDerivAt_id' t).sub_const t).div_const (1-t^2))
  refine ⟨_, hg.sub_const _, ?_⟩
  unfold flux
  field_simp

theorem free_ae (s : Finset ℝ) : ∀ᵐ z ∂μ n, Free s z :=
  ae_all_iff.mpr fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => marginal) (i := i)).eventually (ae_free s)

theorem avg_identity (hc : Continuous f) (hd : Diff s f)
    (hi : Integrable (flux f).uncurry (marginal.prod (μ n))) :
    Polar (fun t => avg f t - avg f 0) (fun t => ∫ z, flux f t z ∂μ n)
      (fun t => avg f t - avg f 0) (fun t => ∫ z, flux f t z ∂μ n) := by
  let H := fun t z => f (join t z) - f (join 0 z)
  have hh : Continuous H.uncurry := (hc.comp cjoin).sub
    (hc.comp ((join_diff (0:ℝ)).continuous.comp continuous_snd))
  have he : (fun t => ∫ z, H t z ∂μ n) = fun t => avg f t - avg f 0 := by
    ext t
    exact integral_sub (int (hc.comp (join_diff t).continuous))
      (int (hc.comp (join_diff _).continuous))
  rw [← he]
  apply avg_diagonal (s := s) hh hi
  · rw [he];exact (cavg hc).sub continuous_const
  · filter_upwards [hi.prod_left_ae,free_ae s] with z hz hu
    exact first_fiber hc hd hu hz

theorem split_combine (t : ℝ) (z : Space n) :
    combine (J (fun y => f (join t y)) z) (flux f t z) ≤ J f (join t z) := by
  have hh : |flux f t z| ≤ |d f (join t z) 0| := by
    rw [flux,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coef_le _)
  rw [← sq_le_sq₀ (combine_nn _ _) (show 0 ≤ J f (join t z) from combine_nn _ _),
    combine_sq,J,combine_sq,J,combine_sq,len_sq,len_sq]
  simp only [tail_d,Fin.sum_univ_succ]
  linarith only [mul_le_mul_of_nonneg_left (sq_le_sq.mpr hh) (sq_nonneg c)]

/-- Bobkov's functional inequality on a cube. No differentiability of a
conditional expectation is needed. -/
theorem bobkov (n : ℕ) (s : Finset ℝ) (F : Space n → ℝ) (hc : Continuous F)
    (hb : ∀ x ∈ cube n, F x ∈ Icc (0:ℝ) 1) (hd : Diff s F)
    (hi : Integrable (fun x => len (d F x)) (μ n)) :
    profile (∫ x, F x ∂μ n) ≤ ∫ x, J F x ∂μ n := by
  induction n with
  | zero =>
    have he (x : Space 0) : F x = F 0 := congrArg F (Subsingleton.elim _ _)
    have h₁ : (∫ x, F x ∂μ 0) = F 0 := by simp [he]
    have h₂ (x : Space 0) : J F x = |profile (F 0)| := by
      simp [J,combine,len,sqNorm,he,Real.sqrt_sq_eq_abs]
    rw [h₁]
    simp_rw [h₂]
    simpa using le_abs_self (profile (F 0))
  | succ n ih =>
    have hv := flux_int hc hi
    have hr := joined (int_J hc hb hi)
    have hB (t) (ht : t ∈ Icc (-1:ℝ) 1) :=
      mean_range (F := fun z => F (join t z)) (hc.comp (join_diff t).continuous)
        (fun _ hz => hb _ (join_cube ht hz))
    rw [join_int hc,int_joined (int_J hc hb hi)]
    apply interval (cavg hc) hv.integral_prod_left hr.integral_prod_left hB (avg_identity hc hd hv)
    filter_upwards [ae_free s, tail_int hc hi, hv.prod_right_ae,hr.prod_right_ae]
      with t ht htl hvt hrt
    have hy := hc.comp (join_diff t).continuous
    have ht' : t ∈ Icc (-1:ℝ) 1 := abs_le.mp ht.1.le
    have hb' : ∀ y, y ∈ cube n → F (join t y) ∈ Icc (0:ℝ) 1 :=
      fun y h => hb _ (join_cube ht' h)
    exact minkowski (int_J hy hb' htl) hvt hrt (split_combine t)
      (profile_nn (hB t ht')) (ih _ hy hb' (tail_diff hd ht) htl)

end Direct
end Face
end CubeLocal
