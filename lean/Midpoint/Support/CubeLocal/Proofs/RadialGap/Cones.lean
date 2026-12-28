-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Face

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

variable {n m : ℕ}

/-- Cone over a positive face, including its boundary. -/
def cone (i : Fin n) : Set (Space n) := {x | ∀ j, |x j| ≤ x i}

theorem measurable_cone (i : Fin n) : MeasurableSet (cone i) := by
  simp only [cone, ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (continuous_apply j |>.abs |>.measurable)
    (measurable_pi_apply _)

private theorem linear_ae_ne (l : Space n →ₗ[ℝ] ℝ) {v : Space n} (hv : l v ≠ 0) :
    ∀ᵐ x : Space n, l x ≠ 0 := by
  have hk : LinearMap.ker l ≠ ⊤ := by
    intro h
    exact hv (LinearMap.mem_ker.mp (show v ∈ LinearMap.ker l by rw [h]; trivial))
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact Measure.addHaar_submodule volume (LinearMap.ker l) hk

private theorem distinct_ae :
    ∀ᵐ x : Space n, (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → |x i| ≠ |x j| := by
  let p : Fin n → Space n →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  refine Eventually.and (ae_all_iff.mpr fun i =>
    linear_ae_ne (p i) (v := Pi.single i 1) (by simp [p])) ?_
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun x hij => (hij h).elim
  filter_upwards [linear_ae_ne (p i - p j) (v := Pi.single i 1) (by simp [p, Pi.single_eq_of_ne (Ne.symm h)]),
    linear_ae_ne (p i + p j) (v := Pi.single i 1) (by simp [p, Pi.single_eq_of_ne (Ne.symm h)])] with x hm hp
  change x i - x j ≠ 0 at hm
  change x i + x j ≠ 0 at hp
  intro _ he
  rcases abs_eq_abs.mp he with he|he
  · exact hm (sub_eq_zero.mpr he)
  · exact hp (by linarith)

theorem cone_sum (hn : 0 < n) {g : Density n} (he : ∀ x, g (-x) = g x) :
    g =ᵐ[volume] fun x => ∑ i : Fin n,
      ((cone i).indicator g x + (cone i).indicator g (-x)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  filter_upwards [distinct_ae (n := n)] with x hx
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) Finset.univ_nonempty
  have hle (j : Fin n) : |x j| ≤ |x i| := hmax j (Finset.mem_univ _)
  rw [Finset.sum_eq_single i]
  · rcases (hx.1 i).lt_or_gt with h|h
    · have hy : -x ∈ cone i := fun j => by
        simpa [abs_of_neg h] using hle j
      have hn : x ∉ cone i := fun h' => by linarith [h' i, abs_nonneg (x i)]
      simp [hy,hn,he]
    · have hy : x ∈ cone i := fun j => by simpa [abs_of_pos h] using hle j
      have hn : -x ∉ cone i := fun h' => by
        have := h' i
        simp at this
        linarith [abs_nonneg (x i)]
      simp [hy,hn]
  · intro j _ hji
    have hlt := lt_of_le_of_ne (hle j) (hx.2 j i hji)
    have hn : x ∉ cone j := fun h' => (not_le.mpr hlt) ((h' i).trans (le_abs_self _))
    have hn' : -x ∉ cone j := fun h' => by
      have h1 := h' i
      simp only [Pi.neg_apply, abs_neg] at h1
      exact (not_le.mpr hlt) (h1.trans (neg_le_abs _))
    simp [hn,hn']
  · simp

theorem integrate_cones (hn : 0 < n) {g : Density n} (hg : Integrable g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x, g x) = 2 * ∑ i : Fin n, ∫ x in cone i, g x := by
  have hi (i : Fin n) := hg.indicator (measurable_cone i)
  have hi' (i : Fin n) : Integrable (fun x => (cone i).indicator g (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable (hi i)
  erw [integral_congr_ae (cone_sum hn he),
    integral_finsetSum _ (fun i _ => (hi i).add (hi' i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi i) (hi' i), integral_neg_eq_self, integral_indicator (measurable_cone i),
    two_mul]

/-- Direction in the i-th face, in deletion order. -/
def theta (i : Fin (m+1)) (z : Space m) : Space (m+1) := i.insertNth 1 z

theorem theta_continuous (i : Fin (m+1)) : Continuous (theta i) :=
  continuous_const.finInsertNth i continuous_id

theorem insert_smul (i : Fin (m+1)) (r : ℝ) (z : Space m) :
    (i.insertNth r (r • z) : Space (m+1)) = r • theta i z := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j <;> simp [theta]

theorem smul_mem_cone (i : Fin (m+1)) {r : ℝ} (hr : 0 < r) (z : Space m) :
    r • theta i z ∈ cone i ↔ z ∈ cube m := by
  constructor
  · intro hx
    have he (j : Fin m) : |z j| ≤ 1 := by
      have hj := hx (i.succAbove j)
      apply (mul_le_mul_iff_right₀ hr).mp
      simpa [theta, abs_mul, abs_of_pos hr] using hj
    exact ⟨fun j => (abs_le.mp (he j)).1, fun j => (abs_le.mp (he j)).2⟩
  · intro hz j
    have ht := insert_mem_cube i hz (right_mem_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1))
    have hj : |theta i z j| ≤ 1 := abs_le.mpr ⟨ht.1 j, ht.2 j⟩
    have hi : theta i z i = 1 := by simp [theta]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, hi]
    exact mul_le_mul_of_nonneg_left hj hr.le

private theorem slice_eq (i : Fin (m+1)) {r : ℝ} (hr : 0 < r) (g : Density (m+1))
    (z : Space m) :
    (cone i).indicator g (i.insertNth r (r • z)) =
      (cube m).indicator (fun y => g (r • theta i y)) z := by
  rw [insert_smul]
  by_cases hz : z ∈ cube m <;> simp [hz, smul_mem_cone i hr]

theorem integral_slice (i : Fin (m+1)) {r : ℝ} (hr : 0 < r) (g : Density (m+1)) :
    (∫ y : Space m, (cone i).indicator g (i.insertNth r y)) =
      ∫ z in cube m, r^m * g (r • theta i z) := by
  have hs := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Space m => (cone i).indicator g (i.insertNth r y)) r (hR := hr.le)
  simp_rw [slice_eq i hr g] at hs
  rw [integral_indicator (cube_body _).compact.measurableSet, smul_eq_mul,
    show Module.finrank ℝ (Space m) = m by simp [Space]] at hs
  rw [integral_const_mul, hs, mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

/-- The Fubini change of variables on one cone. Absolute integrability
after the rescaling follows by applying the very same slice formula to
the norm. This works for arbitrary measurable integrable test functions. -/
theorem integral_cone (i : Fin (m+1)) {g : Density (m+1)}
    (hg : Integrable g) (hm : Measurable g) :
    (∫ x in cone i, g x) =
      ∫ z in cube m, ∫ r in Ioi (0:ℝ), r^m * g (r • theta i z) := by
  let e : ℝ × Space m ≃ᵐ Space (m+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).symm _
  let B := fun p : ℝ × Space m => (cone i).indicator g (i.insertNth p.1 p.2)
  have hi : Integrable B ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hem.integrable_comp_of_integrable (hg.indicator (measurable_cone i))
  let G := fun p : ℝ × Space m => p.1^m * g (p.1 • theta i p.2)
  have hG : Integrable G ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (cube m))) := by
    have hgm : Measurable G :=
      (measurable_fst.pow_const m).mul (hm.comp
        (continuous_fst.smul ((theta_continuous i).comp continuous_snd)).measurable)
    apply (integrable_prod_iff hgm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
        ae_restrict_of_ae hi.prod_right_ae] with r hr hir
      have hr' : 0 < r := hr
      have hi' := (hir.comp_smul hr'.ne').const_mul (r^m)
      apply hi'.integrableOn.congr_fun _ (cube_body m).compact.measurableSet
      intro z hz
      simp [G, B, slice_eq i hr' g, hz]
    · apply hi.integral_norm_prod_left.integrableOn.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
      have hr' : 0 < r := hr
      have he := integral_slice i hr' (fun x => ‖g x‖)
      simpa only [B, G, norm_mul, norm_indicator_eq_indicator_norm,
        show ‖r^m‖ = r^m by rw [Real.norm_eq_abs, abs_of_pos (pow_pos hr' m)]] using he
  rw [← integral_indicator (measurable_cone i), ← hem.integral_comp', Measure.volume_eq_prod]
  change (∫ p, B p ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_prod _ hi]
  have hz : ∀ r : ℝ, r ∉ Ici (0:ℝ) → (∫ z : Space m, B (r,z)) = 0 := by
    intro r hr
    have hno (z : Space m) : i.insertNth r z ∉ cone i := by
      intro hc
      have hl : |r| ≤ r := by simpa using hc i
      exact hr ((abs_nonneg r).trans hl)
    simp [B, hno]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Ici_eq_integral_Ioi]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => integral_slice i hr g)) ?_
  exact (integral_prod G hG).symm.trans (integral_prod_symm G hG)

/-- Uniform choice of the positive face suffices for every even integrand. -/
theorem integral_faces {g : Density (m+1)} (hg : Integrable g) (hm : Measurable g)
    (he : ∀ x, g (-x) = g x) :
    (∫ x, g x) = 2 * ∑ i : Fin (m+1), ∫ z in cube m,
      ∫ r in Ioi (0:ℝ), r^m * g (r • theta i z) := by
  rw [integrate_cones (Nat.succ_pos m) hg he]
  simp_rw [integral_cone _ hg hm]

end RadialGap
end CubeLocal
