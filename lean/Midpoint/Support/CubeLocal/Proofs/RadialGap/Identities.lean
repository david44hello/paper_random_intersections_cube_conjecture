-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Rays
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Average

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

variable {m : ℕ} {K : Set (Space (m+1))}

theorem mean_D : E (D (m := m)) = 0 := by
  have hcoord (i : Fin m) : (∫ z in cube m, (z i)^2) = vol (cube m) / 3 := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ l =>
      rw [integrate_coordinate i (by
        apply ContinuousOn.integrableOn_compact (cube_body _).compact
        fun_prop)]
      simp only [Fin.insertNth_apply_same, integral_pow, setIntegral_const, smul_eq_mul]
      change vol (cube l) * _ = _
      rw [cube_vol, cube_vol, pow_succ]
      norm_num
      ring
  have hsq : (∫ z in cube m, sqNorm z) = m * (vol (cube m) / 3) := by
    unfold sqNorm
    rw [integral_finsetSum _ (fun i _ =>
      (show Continuous (fun z : Space m => z i ^ 2) by fun_prop).continuousOn.integrableOn_compact
        (cube_body m).compact)]
    simp [hcoord]
  have hct : Continuous (sqNorm (n := m)) := by unfold sqNorm; fun_prop
  unfold E D
  rw [integral_sub ((hct.continuousOn.integrableOn_compact (cube_body m).compact).const_mul _)
    (integrableOn_const (cube_body m).compact.measure_lt_top.ne), integral_const_mul, hsq,
    setIntegral_const, smul_eq_mul]
  change (3 * (m * (vol (cube m) / 3)) - vol (cube m) * m) / _ = _
  ring

/-- Normalization by cube volume and dimension, common to all three
geometric applications of the cone formula. -/
theorem ratio_from_rays {g : Density (m+1)} (hg : Integrable g) (hm : Measurable g)
    (he : ∀ x, g (-x) = g x) (k : ℝ) (w : Fin (m+1) → Density m)
    (hw : ∀ i z, z ∈ cube m →
      k * (∫ r in Ioi (0:ℝ), r^m * g (r • theta i z)) = w i z) :
    k * (∫ x, g x) / (((m+1:ℕ):ℝ) * vol (cube (m+1))) = avg (fun i => E (w i)) := by
  rw [integral_faces hg hm he, avg]
  have heq (i : Fin (m+1)) : E (w i) = k * (∫ z in cube m,
      ∫ r in Ioi (0:ℝ), r^m * g (r • theta i z)) / vol (cube m) := by
    rw [E, ← integral_const_mul]
    exact congrArg (fun t => t / vol (cube m)) (setIntegral_congr_fun
      (cube_body m).compact.measurableSet fun z hz => (hw i z hz).symm)
  simp_rw [heq]
  rw [← Finset.sum_div, ← Finset.mul_sum, cube_vol, cube_vol, pow_succ]
  ring

private theorem volume_from_rays {S : Set (Space (m+1))} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (he : ∀ x, -x ∈ S ↔ x ∈ S) (w : Fin (m+1) → Density m)
    (hw : ∀ i z, z ∈ cube m →
      (∫ r in Ioi (0:ℝ), r^m * S.indicator (fun _ => (1:ℝ)) (r • theta i z)) =
        w i z / ((m+1:ℕ):ℝ)) :
    vol S / vol (cube (m+1)) = avg (fun i => E (w i)) := by
  let g := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable g := (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  have hm : Measurable g := measurable_const.indicator hS
  have hneg (x : Space (m+1)) : g (-x) = g x := by
    by_cases hx : x ∈ S
    · simp [g, hx, (he x).mpr hx]
    · simp [g, hx, mt (he x).mp hx]
  have hn : ((m+1:ℕ):ℝ) ≠ 0 := by positivity
  have hr := ratio_from_rays hi hm hneg ((m+1:ℕ):ℝ) w (fun i z hz => by
    unfold g
    rw [hw i z hz, mul_div_cancel₀ _ hn])
  rw [mul_div_mul_left _ _ hn, show (∫ x, g x) = vol S by
    simp only [g, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, vol]] at hr
  exact hr

theorem neg_mem_body {n : ℕ} {S : Set (Space n)} (hS : Body S) (x : Space n) :
    -x ∈ S ↔ x ∈ S :=
  ⟨fun hx => by simpa using hS.symm _ hx, hS.symm x⟩

theorem volume_identity (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K) :
    1 - a K = avg (fun i => E (fun z => P (m+1) (profile K i z))) := by
  rw [a, sub_sub_cancel]
  exact volume_from_rays hK.compact.measurableSet hK.compact.measure_lt_top.ne
    (neg_mem_body hK) _ (fun i z _ => ray_volume hK h0 i z)

theorem deviation_identity (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K) :
    vol (K ∆ cube (m+1)) / vol (cube (m+1)) =
      avg (fun i => E (fun z => |P (m+1) (profile K i z) - 1|)) := by
  have hQ := cube_body (m+1)
  apply volume_from_rays (hK.compact.measurableSet.symmDiff hQ.compact.measurableSet)
    ((lt_of_le_of_lt (measure_mono symmDiff_subset_union)
      (hK.compact.union hQ.compact).measure_lt_top).ne)
  · simp [mem_symmDiff, neg_mem_body hK, neg_mem_body hQ]
  · exact fun i _ hz => ray_deviation hK h0 i hz

theorem continuous_P_profile (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (j : ℕ) : Continuous (fun z => P j (profile K i z)) := by
  simp_rw [← rad_pow]
  exact (((continuous_gauge hK.convex (mem_interior_iff_mem_nhds.mp h0)).comp
    (theta_continuous i)).inv₀ (fun z => (gauge_theta_pos hK h0 i z).ne')).pow j

theorem continuous_H_profile (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) (j : ℕ) : Continuous (fun z => H j (profile K i z)) :=
  (continuous_const.sub (continuous_P_profile hK h0 i j)).div_const _

theorem deficit_identity (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K) :
    a K = ((m+1:ℕ):ℝ) * avg (fun i => E (fun z => H (m+1) (profile K i z))) := by
  have he (i : Fin (m+1)) :
      ((m+1:ℕ):ℝ) * E (fun z => H (m+1) (profile K i z)) =
        1 - E (fun z => P (m+1) (profile K i z)) := by
    rw [← E_mul]
    simp_rw [mul_H (Nat.succ_pos m)]
    rw [E_sub (integrableOn_const (cube_body m).compact.measure_lt_top.ne)
      ((continuous_P_profile hK h0 i _).continuousOn.integrableOn_compact (cube_body _).compact),
      E_const]
  rw [← avg_mul]
  simp_rw [he]
  rw [avg_sub, avg_const (Nat.succ_pos m), ← volume_identity hK h0, sub_sub_cancel]

theorem E_add {f g : Density m} (hf : IntegrableOn f (cube m)) (hg : IntegrableOn g (cube m)) :
    E (fun z => f z + g z) = E f + E g := by
  rw [E, E, E, integral_add hf hg, add_div]

private theorem moment_on_face (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K)
    (i : Fin (m+1)) :
    E (fun z => 3 * (sqNorm (theta i z) *
      (P (m+1+2) (profile K i z) / ((m+1+2:ℕ):ℝ)))) =
    1 - ((((m+1:ℕ):ℝ) + 2) * E (fun z => H (m+1+2) (profile K i z)) +
      L (fun z => H (m+1+2) (profile K i z))) := by
  let j := m+1+2
  let g := fun z => H j (profile K i z)
  have hj : 0 < j := by unfold j; omega
  have hjc : (j:ℝ) = ((m+1:ℕ):ℝ) + 2 := by unfold j; push_cast; rfl
  have he (z : Space m) : 3 * (sqNorm (theta i z) * (P j (profile K i z) / (j:ℝ))) =
      (1 + (j:ℝ)⁻¹ * D z) - ((j:ℝ) * g z + D z * g z) := by
    rw [← mul_assoc, sqNorm_theta, ← hjc]
    have hu : (j:ℝ) * g z = 1 - P j (profile K i z) := mul_H hj _
    rw [show P j (profile K i z) = 1 - (j:ℝ)*g z by linarith only [hu]]
    field_simp
  have hg : Continuous g := continuous_H_profile hK h0 i j
  have hD : Continuous (fun z : Space m => D z) := continuous_D
  have h1 : IntegrableOn (fun _ : Space m => (1:ℝ)) (cube m) :=
    integrableOn_const (cube_body _).compact.measure_lt_top.ne
  have h2 : IntegrableOn (fun z => (j:ℝ)⁻¹ * D z) (cube m) :=
    (continuous_const.mul hD).continuousOn.integrableOn_compact (cube_body _).compact
  have h3 : IntegrableOn (fun z => (j:ℝ) * g z) (cube m) :=
    (continuous_const.mul hg).continuousOn.integrableOn_compact (cube_body _).compact
  have h4 : IntegrableOn (fun z => D z * g z) (cube m) :=
    (hD.mul hg).continuousOn.integrableOn_compact (cube_body _).compact
  change E (fun z => 3 * (sqNorm (theta i z) * (P j (profile K i z) / (j:ℝ)))) =
    1 - ((((m+1:ℕ):ℝ) + 2) * E g + L g)
  simp_rw [he]
  erw [E_sub (h1.add h2) (h3.add h4)]
  erw [E_add h1 h2, E_add h3 h4, E_mul, E_mul, E_const, mean_D, mul_zero, add_zero, hjc]
  rfl

theorem moment_identity (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K) :
    c K = avg (fun i => (((m+1:ℕ):ℝ)+2) * E (fun z => H (m+1+2) (profile K i z)) +
      L (fun z => H (m+1+2) (profile K i z))) := by
  have hsq : Continuous (sqNorm (n := m+1)) := by unfold sqNorm; fun_prop
  have hi : Integrable (K.indicator sqNorm) :=
    (integrable_indicator_iff hK.compact.measurableSet).mpr
      (hsq.continuousOn.integrableOn_compact hK.compact)
  have he (x : Space (m+1)) : K.indicator sqNorm (-x) = K.indicator sqNorm x := by
    by_cases hx : x ∈ K
    · simp [hx, hK.symm x hx, sqNorm]
    · simp [hx, mt (neg_mem_body hK x).mp hx]
  have hr := ratio_from_rays hi (hsq.measurable.indicator hK.compact.measurableSet) he 3
    (fun i z => 3 * (sqNorm (theta i z) *
      (P (m+1+2) (profile K i z) / ((m+1+2:ℕ):ℝ))))
    (fun i z _ => congrArg (fun t : ℝ => 3 * t) (ray_moment hK h0 i z))
  rw [integral_indicator hK.compact.measurableSet] at hr
  rw [c, hr]
  simp_rw [moment_on_face hK h0]
  rw [avg_sub, avg_const (Nat.succ_pos m), sub_sub_cancel]

/-- The full change of variables for the gauge of a symmetric convex body.
No smallness, smoothness or centering is required. -/
theorem radialIdentities (hK : Body K) (h0 : (0 : Space (m+1)) ∈ interior K) :
    RadialIdentities K (fun i z => gauge K (i.insertNth (1:ℝ) z) - 1) :=
  ⟨volume_identity hK h0, deficit_identity hK h0,
    moment_identity hK h0, deviation_identity hK h0⟩

end RadialGap
end CubeLocal
