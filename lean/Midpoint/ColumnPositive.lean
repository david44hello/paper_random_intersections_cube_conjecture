-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Examples

@[expose] public section
noncomputable section
open CubeLocal MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Midpoint

/-- A continuous compactly supported nonnegative density of unit integral induces a
probability measure via `law`. -/
theorem law_isProbabilityMeasure {n : ℕ} {p : Density n}
    (hp_cont : Continuous p) (hp_supp : HasCompactSupport p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_mass : (∫ x, p x) = 1) :
    IsProbabilityMeasure (law p) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp_cont.integrable_of_hasCompactSupport hp_supp)
      (Eventually.of_forall hp_nonneg),
    hp_mass, ENNReal.ofReal_one]

/-- The measure `law p` is concentrated on any measurable set containing `tsupport p`. -/
theorem law_ae_mem_of_tsupport_subset {n : ℕ} {p : Density n} {R : Set (Space n)}
    (hR : MeasurableSet R) (hp_tsupp : tsupport p ⊆ R) :
    ∀ᵐ x ∂law p, x ∈ R := by
  rw [ae_iff]
  change (law p) Rᶜ = 0
  rw [law, withDensity_apply _ hR.compl]
  have hzero : EqOn (fun x => ENNReal.ofReal (p x)) 0 Rᶜ := by
    intro x hx
    have hpx : p x = 0 := by
      by_contra hne
      exact hx (hp_tsupp (subset_tsupport p hne))
    simp [hpx]
  rw [setLIntegral_congr_fun hR.compl hzero]
  simp

/-- Each diagonal entry of an admissible matrix field has strictly positive Lebesgue integral. -/
theorem admissible_diag_integral_pos {n : ℕ} {p : Density n} {R : Set (Space n)}
    (hp_cont : Continuous p) (hp_supp : HasCompactSupport p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_mass : (∫ x, p x) = 1)
    {F : Field n} (hF : Admissible p R F) (i : Fin n) :
    0 < ∫ x, F.H x i i := by
  have : IsProbabilityMeasure (law p) :=
    law_isProbabilityMeasure hp_cont hp_supp hp_nonneg hp_mass
  rcases hF with ⟨hH_int, _, _, hH_nn_all, hH_pos_all, _⟩
  have hH_nn : 0 ≤ᵐ[volume] fun x => F.H x i i :=
    hH_nn_all.mono fun _ hx => hx i
  refine lt_of_le_of_ne (integral_nonneg_of_ae hH_nn) ?_
  intro h_eq
  have h_zero_vol : (fun x => F.H x i i) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hH_nn (hH_int i i)).mp h_eq.symm
  have h_ac : law p ≪ volume := withDensity_absolutelyContinuous volume _
  have h_zero_law : ∀ᵐ x ∂law p, F.H x i i = 0 := h_ac.ae_le h_zero_vol
  have h_pos_law : ∀ᵐ x ∂law p, 0 < F.H x i i := hH_pos_all.mono fun _ hx => hx i
  have h_false : ∀ᵐ x ∂law p, False := by
    filter_upwards [h_zero_law, h_pos_law] with x hx0 hxpos
    linarith
  rw [ae_iff] at h_false
  simp at h_false

/-- Against a bounded mean-zero function on a probability space, the pairing with an integrable
function `g` is bounded by the uniform bound times the expected pairwise absolute difference. -/
theorem abs_integral_mul_le_prod_abs_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {φ g : α → ℝ} {M : ℝ}
    (hφ_meas : AEStronglyMeasurable φ μ) (hM : ∀ x, |φ x| ≤ M)
    (hφ_mean : (∫ x, φ x ∂μ) = 0) (hg : Integrable g μ) :
    |∫ x, φ x * g x ∂μ| ≤ M * ∫ z, |g z.1 - g z.2| ∂μ.prod μ := by
  have hM_norm : ∀ᵐ x ∂μ, ‖φ x‖ ≤ M :=
    Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x
  have hφ_int : Integrable φ μ := (integrable_const M).mono' hφ_meas hM_norm
  have hφg_int : Integrable (fun x => φ x * g x) μ := hg.bdd_mul hφ_meas hM_norm
  let ν : Measure (α × α) := μ.prod μ
  have hu₁ : Integrable (fun z : α × α => (φ z.1 * g z.1) * (1 : ℝ)) ν :=
    hφg_int.mul_prod (integrable_const 1)
  have hu₂ : Integrable (fun z : α × α => φ z.1 * g z.2) ν :=
    hφ_int.mul_prod hg
  have hu_eq : (fun z : α × α => φ z.1 * (g z.1 - g z.2)) =
      fun z => (φ z.1 * g z.1) * (1 : ℝ) - φ z.1 * g z.2 := by
    ext z
    ring
  have hu : Integrable (fun z : α × α => φ z.1 * (g z.1 - g z.2)) ν := by
    rw [hu_eq]
    exact hu₁.sub hu₂
  have h_id : (∫ x, φ x * g x ∂μ) = ∫ z, φ z.1 * (g z.1 - g z.2) ∂ν := by
    rw [hu_eq, integral_sub hu₁ hu₂,
      integral_prod_mul (fun x => φ x * g x) (fun _ : α => (1 : ℝ)),
      integral_prod_mul φ g, hφ_mean, zero_mul, sub_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  have hv₁ : Integrable (fun z : α × α => g z.1 * (1 : ℝ)) ν :=
    hg.mul_prod (integrable_const 1)
  have hv₂ : Integrable (fun z : α × α => (1 : ℝ) * g z.2) ν :=
    (integrable_const 1).mul_prod hg
  have hv_eq : (fun z : α × α => g z.1 - g z.2) =
      fun z => g z.1 * (1 : ℝ) - (1 : ℝ) * g z.2 := by
    ext z
    ring
  have hdiff : Integrable (fun z : α × α => g z.1 - g z.2) ν := by
    rw [hv_eq]
    exact hv₁.sub hv₂
  have hdiff_abs : Integrable (fun z : α × α => |g z.1 - g z.2|) ν := by
    simpa only [Real.norm_eq_abs] using hdiff.norm
  have hhu_abs : Integrable (fun z : α × α => |φ z.1 * (g z.1 - g z.2)|) ν := by
    simpa only [Real.norm_eq_abs] using hu.norm
  calc
    |∫ x, φ x * g x ∂μ| = |∫ z, φ z.1 * (g z.1 - g z.2) ∂ν| := by rw [h_id]
    _ ≤ ∫ z, |φ z.1 * (g z.1 - g z.2)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, M * |g z.1 - g z.2| ∂ν := by
      refine integral_mono hhu_abs (hdiff_abs.const_mul M) fun z => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM z.1) (abs_nonneg _)
    _ = M * ∫ z, |g z.1 - g z.2| ∂ν := integral_const_mul _ _

private theorem abs_integral_le_mul_measureReal_univ {n : ℕ}
    (η : Measure (Space n)) [IsFiniteMeasure η] {φ : Space n → ℝ} {M : ℝ}
    (hφ_cont : Continuous φ) (hM : ∀ x, |φ x| ≤ M) :
    |∫ x, φ x ∂η| ≤ M * η.real univ := by
  have hφ_int : Integrable φ η :=
    (integrable_const M).mono' hφ_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)
  have hφ_abs : Integrable (fun x => |φ x|) η := by
    simpa only [Real.norm_eq_abs] using hφ_int.norm
  calc
    |∫ x, φ x ∂η| ≤ ∫ x, |φ x| ∂η := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Space n, M ∂η := integral_mono hφ_abs (integrable_const M) hM
    _ = M * η.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- Pairing a continuous bounded function against a signed measure via `signedPair` is bounded
by the uniform bound times the total variation mass. -/
theorem abs_signedPair_le_totalVariation {n : ℕ} (σ : SignedMeasure (Space n))
    {φ : Space n → ℝ} {M : ℝ} (hφ_cont : Continuous φ) (hM : ∀ x, |φ x| ≤ M) :
    |signedPair σ φ| ≤ M * σ.totalVariation.real univ := by
  let σp := σ.toJordanDecomposition.posPart
  let σm := σ.toJordanDecomposition.negPart
  have htri : |signedPair σ φ| ≤ |∫ x, φ x ∂σp| + |∫ x, φ x ∂σm| := by
    simpa only [signedPair, Real.norm_eq_abs] using
      norm_sub_le (∫ x, φ x ∂σp) (∫ x, φ x ∂σm)
  have hp := abs_integral_le_mul_measureReal_univ σp hφ_cont hM
  have hm := abs_integral_le_mul_measureReal_univ σm hφ_cont hM
  have htv : σ.totalVariation.real univ = σp.real univ + σm.real univ := by
    rw [SignedMeasure.totalVariation, Measure.real, add_apply,
      ENNReal.toReal_add (measure_ne_top σp univ) (measure_ne_top σm univ)]
    rfl
  rw [htv, mul_add]
  linarith

/-- Given a compact set `R` carrying a probability measure `μ`, construct a compactly supported
smooth test function `φ` of `μ`-mean zero that agrees near every point of `R` with the centered
coordinate `y ↦ y i - m`. -/
theorem exists_centered_coord_test {n : ℕ} {R : Set (Space n)} (hR : IsCompact R)
    (μ : Measure (Space n)) [IsProbabilityMeasure μ] (hμR : ∀ᵐ x ∂μ, x ∈ R) (i : Fin n) :
    ∃ (φ : Space n → ℝ) (m M : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ 0 < M ∧ (∀ x, |φ x| ≤ M) ∧
      (∫ x, φ x ∂μ) = 0 ∧ ∀ x ∈ R, φ =ᶠ[𝓝 x] fun y : Space n => y i - m := by
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn continuousOn_id
  let r : ℝ := max C 0 + 1
  have hr : 0 < r := by positivity
  let B : ContDiffBump (0 : Space n) :=
    { rIn := r
      rOut := r + 1
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  have hR_ball : ∀ x ∈ R, x ∈ Metric.ball (0 : Space n) B.rIn := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    exact (hC x hx).trans_lt (lt_add_of_le_of_pos (le_max_left C 0) zero_lt_one)
  let ψ : Space n → ℝ := fun y => B y * y i
  have hψ_diff : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    B.contDiff.mul (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact B.hasCompactSupport fun x hx =>
      subset_tsupport B (mul_ne_zero_iff.mp hx).1
  let m : ℝ := ∫ y, ψ y ∂μ
  let φ : Space n → ℝ := fun x => B x * (x i - m)
  have hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ :=
    B.contDiff.mul ((contDiff_apply ℝ (fun _ : Fin n => ℝ) i).sub contDiff_const)
  have hφ_supp : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact B.hasCompactSupport fun x hx =>
      subset_tsupport B (mul_ne_zero_iff.mp hx).1
  obtain ⟨Cφ, hCφ⟩ := hφ_supp.exists_bound_of_continuous hφ_diff.continuous
  let M : ℝ := max Cφ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right Cφ 1)
  have hM_bound : ∀ x, |φ x| ≤ M := by
    intro x
    have hx : |φ x| ≤ Cφ := by simpa only [Real.norm_eq_abs] using hCφ x
    exact hx.trans (le_max_left Cφ 1)
  have hB_int : Integrable (B : Space n → ℝ) μ :=
    B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport
  have hψ_int : Integrable ψ μ :=
    hψ_diff.continuous.integrable_of_hasCompactSupport hψ_supp
  have hB_ae_one : (B : Space n → ℝ) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [hμR] with x hx
    exact B.one_of_mem_closedBall (Metric.ball_subset_closedBall (hR_ball x hx))
  have hB_mean : (∫ x, B x ∂μ) = 1 := by
    rw [integral_congr_ae hB_ae_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hφ_mean : (∫ x, φ x ∂μ) = 0 := by
    have hφ_eq : φ = fun x => ψ x - m * B x := by
      ext x
      dsimp only [φ, ψ]
      ring
    rw [hφ_eq, integral_sub hψ_int (hB_int.const_mul m), integral_const_mul, hB_mean, mul_one]
    exact sub_self m
  have hφ_loc : ∀ x ∈ R, φ =ᶠ[𝓝 x] fun y : Space n => y i - m := by
    intro x hx
    filter_upwards [B.eventuallyEq_one_of_mem_ball (hR_ball x hx)] with y hy
    simp [φ, hy]
  exact ⟨φ, m, M, hφ_diff, hφ_supp, hM_pos, hM_bound, hφ_mean, hφ_loc⟩

/-- Evaluating the distributional divergence pairing on a test function that agrees with
`y ↦ y i - m` near `R` extracts the integral of the `i`-th diagonal entry `F.H · i i`. -/
theorem admissible_lhs_centered_coord {n : ℕ} {p : Density n} {R : Set (Space n)}
    {F : Field n} (hF : Admissible p R F) {φ : Space n → ℝ} {i : Fin n} {m : ℝ}
    (hφ_loc : ∀ x ∈ R, φ =ᶠ[𝓝 x] fun y : Space n => y i - m) :
    (∫ x, ∑ j, F.H x j i * fderiv ℝ φ x (Pi.single j 1)) = ∫ x, F.H x i i := by
  rcases hF with ⟨_, hH_out, _, _, _, _⟩
  congr 1
  ext x
  by_cases hx : x ∈ R
  · let L : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hfderiv : fderiv ℝ (fun y : Space n => y i - m) x = L :=
      ((L.hasFDerivAt (x := x)).sub_const m).fderiv
    rw [(hφ_loc x hx).fderiv_eq, hfderiv]
    rw [Finset.sum_eq_single i]
    · change F.H x i i * (Pi.single i (1 : ℝ) : Space n) i = F.H x i i
      simp
    · intro j _ hji
      change F.H x j i * (Pi.single j (1 : ℝ) : Space n) i = 0
      rw [Pi.single_eq_of_ne' hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp [hH_out x hx]

/-- Direct quantitative lower bound on `columnCost p F i` in terms of the diagonal integral
`∫ x, F.H x i i` and the uniform bound `M` of a smooth compactly supported centered coordinate
test function. -/
theorem diag_integral_le_mul_columnCost {n : ℕ} {p : Density n} {R : Set (Space n)}
    (hp_cont : Continuous p) (hp_supp : HasCompactSupport p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_mass : (∫ x, p x) = 1)
    {F : Field n} (hF : Admissible p R F) {φ : Space n → ℝ} {i : Fin n} {m M : ℝ}
    (hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_supp : HasCompactSupport φ)
    (hM_pos : 0 < M) (hM_bound : ∀ x, |φ x| ≤ M) (hφ_mean : (∫ x, φ x ∂law p) = 0)
    (hφ_loc : ∀ x ∈ R, φ =ᶠ[𝓝 x] fun y : Space n => y i - m) :
    Real.sqrt 3 * (∫ x, F.H x i i) ≤ 2 * M * columnCost p F i := by
  have : IsProbabilityMeasure (law p) :=
    law_isProbabilityMeasure hp_cont hp_supp hp_nonneg hp_mass
  have h_lhs : (∫ x, ∑ j, F.H x j i * fderiv ℝ φ x (Pi.single j 1)) = ∫ x, F.H x i i :=
    admissible_lhs_centered_coord hF hφ_loc
  obtain ⟨hg_int, _, h_ibp⟩ := hF.2.2.2.2.2 i
  have h_eq : (∫ x, F.H x i i) =
      (∫ x, φ x * F.g i x ∂law p) + signedPair (F.σ i) φ := by
    rw [← h_lhs]
    exact h_ibp φ hφ_diff hφ_supp
  have h_g_bound : |∫ x, φ x * F.g i x ∂law p| ≤
      M * ∫ z, |F.g i z.1 - F.g i z.2| ∂(law p).prod (law p) :=
    abs_integral_mul_le_prod_abs_sub hφ_diff.continuous.aestronglyMeasurable
      hM_bound hφ_mean hg_int
  have h_σ_bound : |signedPair (F.σ i) φ| ≤ M * (F.σ i).totalVariation.real univ :=
    abs_signedPair_le_totalVariation (F.σ i) hφ_diff.continuous hM_bound
  have h_tv_nonneg : 0 ≤ (F.σ i).totalVariation.real univ := measureReal_nonneg
  have h_sum_le : (∫ x, F.H x i i) ≤
      2 * M * ((∫ z, |F.g i z.1 - F.g i z.2| ∂(law p).prod (law p)) / 2 +
        (F.σ i).totalVariation.real univ) := by
    have h1 : (∫ x, φ x * F.g i x ∂law p) ≤ |∫ x, φ x * F.g i x ∂law p| := le_abs_self _
    have h2 : signedPair (F.σ i) φ ≤ |signedPair (F.σ i) φ| := le_abs_self _
    nlinarith
  have h_sqrt_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h_mul := mul_le_mul_of_nonneg_left h_sum_le h_sqrt_nonneg
  unfold columnCost
  linarith

/-- Strict positivity of `columnCost` for an admissible field supported on any compact set `R`
containing `tsupport p`. -/
theorem columnCost_pos_of_isCompact {n : ℕ} {p : Density n} {R : Set (Space n)}
    (hp_cont : Continuous p) (hp_supp : HasCompactSupport p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_mass : (∫ x, p x) = 1)
    (hR : IsCompact R) (hp_tsupp : tsupport p ⊆ R)
    {F : Field n} (hF : Admissible p R F) (i : Fin n) :
    0 < columnCost p F i := by
  have : IsProbabilityMeasure (law p) :=
    law_isProbabilityMeasure hp_cont hp_supp hp_nonneg hp_mass
  have hμR : ∀ᵐ x ∂law p, x ∈ R :=
    law_ae_mem_of_tsupport_subset hR.isClosed.measurableSet hp_tsupp
  obtain ⟨φ, m, M, hφ_diff, hφ_supp, hM_pos, hM_bound, hφ_mean, hφ_loc⟩ :=
    exists_centered_coord_test hR (law p) hμR i
  have h_diag_pos : 0 < ∫ x, F.H x i i :=
    admissible_diag_integral_pos hp_cont hp_supp hp_nonneg hp_mass hF i
  have h_bound : Real.sqrt 3 * (∫ x, F.H x i i) ≤ 2 * M * columnCost p F i :=
    diag_integral_le_mul_columnCost hp_cont hp_supp hp_nonneg hp_mass hF
      hφ_diff hφ_supp hM_pos hM_bound hφ_mean hφ_loc
  have h_lhs_pos : 0 < Real.sqrt 3 * (∫ x, F.H x i i) :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) h_diag_pos
  have h_rhs_pos : 0 < 2 * M * columnCost p F i := h_lhs_pos.trans_le h_bound
  exact pos_of_mul_pos_right h_rhs_pos (by positivity)

/-- Each `columnCost` of an admissible field on a closed coordinate box enclosing `tsupport p`
in its interior is strictly positive. -/
theorem columnCost_pos {n : ℕ} {p : Density n} {a b : Space n}
    (hp_cont : Continuous p) (hp_supp : HasCompactSupport p)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_mass : (∫ x, p x) = 1)
    (hp_tsupp : tsupport p ⊆ interior (Icc a b))
    {F : Field n} (hF : Admissible p (Icc a b) F) (i : Fin n) :
    0 < columnCost p F i :=
  columnCost_pos_of_isCompact hp_cont hp_supp hp_nonneg hp_mass
    isCompact_Icc (hp_tsupp.trans interior_subset) hF i

/-- The positive `columnCost` clause of `EntropyDual` (Theorem 4.1). -/
theorem entropyDual_columnCost_pos :
    ∀ n : ℕ, 1 ≤ n → ∀ (p : Density n) (a b : Space n),
      Continuous p → HasCompactSupport p → (∀ x, 0 ≤ p x) → (∫ x, p x) = 1 →
      tsupport p ⊆ interior (Icc a b) →
      ∀ F : Field n, Admissible p (Icc a b) F → ∀ i, 0 < columnCost p F i := by
  intro n _ p a b hp_cont hp_supp hp_nonneg hp_mass hp_tsupp F hF i
  exact columnCost_pos hp_cont hp_supp hp_nonneg hp_mass hp_tsupp hF i

/-- Reduction of `EntropyDual` to its `IsLUB` clause, discharging the positive `columnCost`
clause via `columnCost_pos`. -/
theorem entropyDual_of_isLUB
    (h : ∀ n : ℕ, 1 ≤ n → ∀ (p : Density n) (a b : Space n),
      Continuous p → HasCompactSupport p → (∀ x, 0 ≤ p x) → (∫ x, p x) = 1 →
      tsupport p ⊆ interior (Icc a b) →
      IsLUB {v : EReal | ∃ F : Field n, Admissible p (Icc a b) F ∧ v = objective p F}
        (↑(entropy p - (n : ℝ) * Real.log (Real.sqrt 12)) : EReal)) :
    EntropyDual := by
  intro n hn p a b hp_cont hp_supp hp_nonneg hp_mass hp_tsupp
  exact ⟨fun F hF i => columnCost_pos hp_cont hp_supp hp_nonneg hp_mass hp_tsupp hF i,
    h n hn p a b hp_cont hp_supp hp_nonneg hp_mass hp_tsupp⟩

end Midpoint
