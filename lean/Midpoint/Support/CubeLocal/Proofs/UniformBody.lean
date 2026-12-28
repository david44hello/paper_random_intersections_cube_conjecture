-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Defs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ} {K : Set (Space n)}

theorem Body.vol_pos (hK : Body K) : 0 < vol K := by
  have hpos : 0 < volume K :=
    (isOpen_interior.measure_pos volume hK.interiorNonempty).trans_le (measure_mono interior_subset)
  have htop : volume K < ⊤ := hK.compact.measure_lt_top
  exact ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt htop)

theorem Body.evenLaw (hK : Body K) : EvenLaw (unif K) := by
  have hvol : 0 < vol K := hK.vol_pos
  have hnonneg : ∀ x, 0 ≤ unif K x := fun x => by
    by_cases hx : x ∈ K <;> simp [unif, hx, hvol.le]
  refine
    { nonneg := hnonneg
      even := fun x => by
        have hmem : -x ∈ K ↔ x ∈ K :=
          ⟨fun h => by simpa using hK.symm (-x) h, hK.symm x⟩
        by_cases hx : x ∈ K
        · simp [unif, hx, hmem.mpr hx]
        · simp [unif, hx, mt hmem.mp hx]
      usc := by
        intro x y hy
        by_cases hle : (vol K)⁻¹ < y
        · refine Filter.Eventually.of_forall fun x' => ?_
          by_cases hx' : x' ∈ K
          · simpa [unif, hx'] using hle
          · simp [unif, hx']
            exact lt_trans (inv_pos.mpr hvol) hle
        · have hx : x ∉ K := by
            intro hxK
            simp [unif, hxK] at hy
            exact hle hy
          have hy0 : 0 < y := by simpa [unif, hx] using hy
          exact Filter.mem_of_superset (hK.compact.isClosed.isOpen_compl.mem_nhds hx) fun x' hx' => by
            have hx'K : x' ∉ K := hx'
            simpa [unif, hx'K] using hy0
      concave := by
        intro x y t ht0 ht1
        have ht1' : 0 < 1 - t := sub_pos.mpr ht1
        by_cases hx : x ∈ K
        · by_cases hy : y ∈ K
          · have hxy : (1 - t) • x + t • y ∈ K :=
              hK.convex hx hy ht1'.le ht0.le (sub_add_cancel 1 t)
            refine le_of_eq ?_
            rw [show unif K x = (vol K)⁻¹ by simp [unif, hx],
              show unif K y = (vol K)⁻¹ by simp [unif, hy],
              show unif K ((1 - t) • x + t • y) = (vol K)⁻¹ by simp [unif, hxy],
              ← Real.rpow_add (inv_pos.mpr hvol), sub_add_cancel, Real.rpow_one]
          · rw [show unif K y = 0 by simp [unif, hy], Real.zero_rpow (ne_of_gt ht0), mul_zero]
            exact hnonneg _
        · rw [show unif K x = 0 by simp [unif, hx], Real.zero_rpow (ne_of_gt ht1'), zero_mul]
          exact hnonneg _
      mass := by
        change (∫ x, K.indicator (fun _ => (vol K)⁻¹) x) = 1
        rw [integral_indicator hK.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ (ne_of_gt hvol) }

theorem Body.entropy (hK : Body K) : CubeLocal.entropy (unif K) = Real.log (vol K) := by
  have hfun : ∀ x, unif K x * Real.log (unif K x) =
      K.indicator (fun _ => (vol K)⁻¹ * Real.log (vol K)⁻¹) x := fun x => by
    by_cases hx : x ∈ K <;> simp [unif, hx]
  rw [CubeLocal.entropy]
  simp_rw [hfun]
  rw [integral_indicator hK.compact.isClosed.measurableSet, setIntegral_const, smul_eq_mul,
    ← mul_assoc]
  change -(vol K * (vol K)⁻¹ * Real.log (vol K)⁻¹) = Real.log (vol K)
  rw [mul_inv_cancel₀ (ne_of_gt hK.vol_pos), one_mul, Real.log_inv, neg_neg]

end CubeLocal
