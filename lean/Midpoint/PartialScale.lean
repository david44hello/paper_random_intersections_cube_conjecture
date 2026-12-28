-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SingleEntrance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped ENNReal Topology

namespace Midpoint

def shrink {n : ℕ} (J : Finset (Fin n)) (r : ℝ) (x : Space n) : Space n :=
  fun j => if j ∈ J then r*x j else x j

theorem shrink_mem_cube {n : ℕ} (J : Finset (Fin n)) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) {x : Space n} (hx : x ∈ cube n) :
    shrink J r x ∈ cube n := by
  change (∀ j, -1 ≤ x j) ∧ (∀ j, x j ≤ 1) at hx
  change (∀ j, -1 ≤ shrink J r x j) ∧
    (∀ j, shrink J r x j ≤ 1)
  constructor
  · intro j
    by_cases hj : j ∈ J
    · simp only [shrink, ite_eq_left hj]
      nlinarith [mul_le_mul_of_nonneg_left (hx.1 j) hr.le]
    · simpa only [shrink, ite_eq_right hj] using hx.1 j
  · intro j
    by_cases hj : j ∈ J
    · simp only [shrink, ite_eq_left hj]
      nlinarith [mul_le_mul_of_nonneg_left (hx.2 j) hr.le]
    · simpa only [shrink, ite_eq_right hj] using hx.2 j

theorem shrink_factor_lower {n : ℕ} (J : Finset (Fin n)) {r : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) :
    r ^ n ≤ ∏ j : Fin n, if j ∈ J then r else 1 := by
  classical
  calc
    r ^ n = ∏ _j : Fin n, r := by simp
    _ ≤ ∏ j : Fin n, if j ∈ J then r else 1 := by
      apply Finset.prod_le_prod₀
      · intro j _
        exact hr.le
      · intro j _
        by_cases hj : j ∈ J
        · simp [hj]
        · simpa only [ite_eq_right hj] using hr'

theorem shrink_image_real {n : ℕ} (J : Finset (Fin n)) {r : ℝ}
    (hr : 0 < r) (T : Set (Space n)) :
    volume.real (shrink J r '' T) =
      (∏ j : Fin n, if j ∈ J then r else 1) * volume.real T := by
  classical
  let d : Fin n → ℝ := fun j => if j ∈ J then r else 1
  let A : Space n →ₗ[ℝ] Space n := (Matrix.diagonal d).mulVecLin
  have hA : (A : Space n → Space n) = shrink J r := by
    funext x j
    change (∑ k : Fin n, (if j = k then d j else 0) * x k) =
      (if j ∈ J then r * x j else x j)
    by_cases hj : j ∈ J <;> simp [d, hj, ite_mul]
  have hdet : LinearMap.det A = ∏ j : Fin n, d j := by
    change LinearMap.det ((Matrix.diagonal d).mulVecLin) = _
    rw [Matrix.det_mulVecLin, Matrix.det_diagonal]
  have hd : 0 ≤ ∏ j : Fin n, d j := by
    apply Finset.prod_nonneg
    intro j _
    dsimp only [d]
    split_ifs
    · exact hr.le
    · norm_num
  change (volume (shrink J r '' T)).toReal =
    (∏ j : Fin n, if j ∈ J then r else 1) * (volume T).toReal
  simpa only [hA, hdet, abs_of_nonneg hd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hd, d] using
    congrArg ENNReal.toReal
      (Measure.addHaar_image_linearMap (volume : Measure (Space n)) A T)

theorem shrink_le {n : ℕ} (J : Finset (Fin n)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 1/2 ≤ r^n) {S : Set (Space n)} (_hS : MeasurableSet S) :
    volume.real (cube n ∩ (shrink J r ⁻¹' S)) ≤
      2 * volume.real (cube n ∩ S) := by
  classical
  let T : Set (Space n) := cube n ∩ (shrink J r ⁻¹' S)
  have himage_subset : shrink J r '' T ⊆ cube n ∩ S := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨shrink_mem_cube J hr hr' hx.1, hx.2⟩
  have hcube_finite : volume (cube n) < ∞ :=
    (isCompact_Icc : IsCompact (cube n)).measure_lt_top
  have hfinite : volume (cube n ∩ S) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt
      (measure_mono (inter_subset_left : cube n ∩ S ⊆ cube n))
      hcube_finite)
  have hmono :
      volume.real (shrink J r '' T) ≤ volume.real (cube n ∩ S) :=
    ENNReal.toReal_mono hfinite (measure_mono himage_subset)
  have hfactor := shrink_factor_lower J hr hr'
  have hhalf :
      (1 / 2 : ℝ) * volume.real T ≤ volume.real (cube n ∩ S) := by
    calc
      (1 / 2 : ℝ) * volume.real T ≤
          (∏ j : Fin n, if j ∈ J then r else 1) * volume.real T :=
        mul_le_mul_of_nonneg_right (hb.trans hfactor) ENNReal.toReal_nonneg
      _ = volume.real (shrink J r '' T) := (shrink_image_real J hr T).symm
      _ ≤ volume.real (cube n ∩ S) := hmono
  change volume.real T ≤ 2 * volume.real (cube n ∩ S)
  linarith only [hhalf]

@[fun_prop] theorem shrink_cont {n : ℕ} (J : Finset (Fin n)) (r : ℝ) :
    Continuous (shrink J r) := by
  apply continuous_pi
  intro j
  by_cases h : j ∈ J <;> simp [shrink,h] <;> fun_prop

theorem shrink_mass {n : ℕ} (J : Finset (Fin n)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hb : 1/2 ≤ r^n) {S : Set (Space n)} (hS : MeasurableSet S) :
    (Face.μ n).real (shrink J r ⁻¹' S) ≤ 2*(Face.μ n).real S := by
  rw [cube_measureReal (hS.preimage (shrink_cont J r).measurable),cube_measureReal hS,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (shrink_le J hr hr' hb hS) (by positivity)

variable {n : ℕ} {K : Set (Space n)}

def gainSet (K : Set (Space n)) (J : Finset (Fin n)) (r t : ℝ) :=
  {x : Space n | (∀ j ∈ J, |x j| ≤ 1-t) ∧ x ∉ K ∧ shrink J r x ∈ K}

theorem gainSet_measure (hK : Inside K) (J : Finset (Fin n))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hb : 1/2 ≤ r^n) (t : ℝ) :
    (Face.μ n).real (gainSet K J r t) ≤ 2 * ∑ j ∈ J, (Face.μ n).real (enter K j r t) := by
  induction J using Finset.induction_on with
  | empty =>
    have he : gainSet K ∅ r t = ∅ := by
      have he : shrink (∅ : Finset (Fin n)) r = id := by ext; simp [shrink]
      ext; simp [gainSet,he]
    simp [he]
  | @insert i J hi ih =>
    have he (x : Space n) : shrink (insert i J) r x = squeezeAxis i r (shrink J r x) := by
      ext j
      by_cases hj : j = i <;> simp [shrink,squeezeAxis,hj,hi]
    have hsub : gainSet K (insert i J) r t ⊆
        (shrink J r ⁻¹' enter K i r t) ∪ gainSet K J r t := by
      rintro x ⟨hx,h₁,h₂⟩
      by_cases h : shrink J r x ∈ K
      · exact Or.inr ⟨fun j hj => hx j (Finset.mem_insert_of_mem hj),h₁,h⟩
      exact Or.inl ⟨by simpa [shrink,hi] using hx i (Finset.mem_insert_self _ _),h,he x ▸ h₂⟩
    rw [Finset.sum_insert hi,mul_add]
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (add_le_add (shrink_mass J hr hr' hb (enter_meas hK i r t)) ih))

theorem gainSet_bound (hK : Inside K) (J : Finset (Fin n))
    {r t : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hb : 1/2 ≤ r^n) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    D t * (Face.μ n).real (gainSet K J r t) ≤ 14*M K ∧
    t^2 * (Face.μ n).real (gainSet K J r t) ≤ 14*(1-r)*M K := by
  have hg := gainSet_measure hK J (by linarith : 0 < r) hr' hb t
  have hs : ∑ j ∈ J, (Face.μ n).real (enter K j r t) ≤
      ∑ j, (Face.μ n).real (enter K j r t) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => measureReal_nonneg)
  have h := hg.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun j _ => (enter_mass hK j hr hr' ht ht').1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun j _ => (enter_mass hK j hr hr' ht ht').2
  rw [← Finset.mul_sum,← Finset.mul_sum,← M_eq_cost hK.body hK.sub hK.signs] at h₁ h₂
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h (D_nonneg ht ht')],
    by linarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]⟩

end Midpoint
