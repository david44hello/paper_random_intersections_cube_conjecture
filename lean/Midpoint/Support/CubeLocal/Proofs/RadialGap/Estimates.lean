-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Face

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open scoped NNReal

variable {m n : ℕ} {δ C : ℝ} {f : Density m} {k : ℝ≥0}

/-- Only the centered estimates from §3 used in the radial comparison. -/
structure Weights (δ C : ℝ) (f : Density m) : Prop where
  gradient : E (gradSq f) ≤ 380 * δ * L f
  square : E (fun z => f z ^ 2) ≤ 1520 * δ * L f
  absolute : E (fun z => |f z|) ≤ C * L f

theorem Weights.nonneg (hC : 0 < C) (hw : Weights δ C f) : 0 ≤ L f := by
  have h0 : 0 ≤ E (fun z => |f z|) :=
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (cube_body _).vol_pos.le
  exact nonneg_of_mul_nonneg_right (h0.trans hw.absolute) hC

theorem difference_mean (h : Small n δ) (hf : Continuous f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) :
    E (fun z => H n (f z)) - E (fun z => H (n+2) (f z)) ≤
      2 * E (fun z => f z ^ 2) := by
  have hi (j : ℕ) := (continuousOn_H h hf hb j).integrableOn_compact
    (μ := volume) (cube_body _).compact
  rw [← E_sub (hi n) (hi (n+2)), ← E_mul]
  refine E_mono ((hi n).sub (hi (n+2))) ?_ (fun z hz => (h.difference (hb z hz)).2)
  exact (continuous_const.mul (hf.pow 2)).continuousOn.integrableOn_compact (cube_body _).compact

theorem facegap_coefficient (h : Small n δ) :
    1 / 2 ≤ 1 - 191*((n:ℝ)+3)*δ - 3040*((n:ℝ)+2)*δ := by
  linarith [h.size, h.delta_le]

/-- Quantitative signed face comparison (facegap), retaining the
pre-rounding coefficient. -/
theorem facegap_exact (h : Small n δ) (hc : ConvexOn ℝ univ f) (hf : LipschitzWith k f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) (hw : Weights δ C f) :
    (1 - 191*((n:ℝ)+3)*δ - 3040*((n:ℝ)+2)*δ) * L f ≤
      L (fun z => H (n+2) (f z)) -
      ((n:ℝ)+2) * (E (fun z => H n (f z)) - E (fun z => H (n+2) (f z))) := by
  have hd := difference_mean h hf.continuous hb
  have h2 := mul_le_mul_of_nonneg_left (hd.trans
    (mul_le_mul_of_nonneg_left hw.square (by norm_num))) (show 0 ≤ (n:ℝ)+2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hw.gradient (show 0 ≤ (n:ℝ)+3 by positivity)
  linarith only [chain_lower h hc hf hb, h2, h3]

theorem facegap (h : Small n δ) (hC : 0 < C) (hc : ConvexOn ℝ univ f) (hf : LipschitzWith k f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) (hw : Weights δ C f) :
    L f / 2 ≤ L (fun z => H (n+2) (f z)) -
      ((n:ℝ)+2) * (E (fun z => H n (f z)) - E (fun z => H (n+2) (f z))) := by
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (by simpa using facegap_coefficient h)
    (hw.nonneg hC)).trans (facegap_exact h hc hf hb hw)

theorem continuousOn_P (h : Small n δ) (hf : Continuous f)
    (hb : ∀ z ∈ cube m, |f z| ≤ δ) (j : ℕ) :
    ContinuousOn (fun z => P j (f z)) (cube m) := by
  exact ((continuousOn_const.add hf.continuousOn).pow j).inv₀
    (fun z hz => (pow_pos (h.base_pos (hb z hz)) _).ne')

theorem radius_mean (h : Small n δ) (hf : Continuous f) (hb : ∀ z ∈ cube m, |f z| ≤ δ) :
    E (fun z => P n (f z)) ≤ 2 := by
  refine le_trans ?_ (E_const (m := m) 2).le
  apply E_mono ((continuousOn_P h hf hb n).integrableOn_compact (cube_body _).compact)
    (integrableOn_const (cube_body m).compact.measure_lt_top.ne)
  intro z hz
  exact (h.power_bounds (by omega : n ≤ n+4) (hb z hz)).2.trans (by norm_num)

theorem deviation_mean (h : Small n δ) (hf : Continuous f) (hb : ∀ z ∈ cube m, |f z| ≤ δ)
    (hw : Weights δ C f) :
    E (fun z => |P n (f z) - 1|) ≤ (2*n*C) * L f := by
  calc
    _ ≤ E (fun z => 2*n * |f z|) :=
      E_mono (((continuousOn_P h hf hb n).sub continuousOn_const).abs.integrableOn_compact
        (cube_body _).compact)
        ((continuous_const.mul hf.abs).continuousOn.integrableOn_compact (cube_body _).compact)
        (fun z hz => h.abs_power_sub_one (hb z hz))
    _ ≤ _ := by
      rw [E_mul, mul_assoc (2*(n:ℝ))]
      exact mul_le_mul_of_nonneg_left hw.absolute (by positivity)

end RadialGap
end CubeLocal
