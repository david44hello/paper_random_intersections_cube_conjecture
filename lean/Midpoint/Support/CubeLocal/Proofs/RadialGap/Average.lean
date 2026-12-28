-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Estimates
public import Midpoint.Support.CubeLocal.Proofs.RadialGap.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff
namespace CubeLocal
namespace RadialGap

open scoped NNReal
variable {m n : ℕ} {δ C : ℝ} {K : Set (Space n)} {f : Fin n → Density m}

/-- Uniform average over positive faces. -/
def avg (v : Fin n → ℝ) := (∑ i, v i) / n

theorem avg_mono {u v : Fin n → ℝ} (h : ∀ i, u i ≤ v i) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem avg_const (hn : 0 < n) (r : ℝ) : avg (n := n) (fun _ => r) = r := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem avg_mul (r : ℝ) (u : Fin n → ℝ) : avg (fun i => r * u i) = r * avg u := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_sub (u v : Fin n → ℝ) :
    avg (fun i => u i - v i) = avg u - avg v := by
  rw [avg, avg, avg, Finset.sum_sub_distrib, sub_div]

/-- The four radial identities. The first two encode the same volume in
different forms, to make their respective uses transparent. -/
structure RadialIdentities (K : Set (Space n)) (f : Fin n → Density m) : Prop where
  volume : 1 - a K = avg (fun i => E (fun z => P n (f i z)))
  deficit : a K = n * avg (fun i => E (fun z => H n (f i z)))
  moment : c K = avg (fun i => ((n:ℝ)+2) * E (fun z => H (n+2) (f i z)) +
    L (fun z => H (n+2) (f i z)))
  deviation : vol (K ∆ cube n) / vol (cube n) =
    avg (fun i => E (fun z => |P n (f i z) - 1|))

structure FaceData (δ C : ℝ) (g : Density m) : Prop where
  convex : ConvexOn ℝ univ g
  lipschitz : ∃ k : ℝ≥0, LipschitzWith k g
  bound : ∀ z ∈ cube m, |g z| ≤ δ
  weights : Weights δ C g

theorem average_signed (h : Small n δ) (hC : 0 < C) (hd : ∀ i, FaceData δ C (f i))
    (hr : RadialIdentities K f) :
    avg (fun i => L (f i)) / 2 ≤ c K - (1 + 2 / (n:ℝ)) * a K := by
  have hn : (0:ℝ) < n := by exact_mod_cast h.n_pos
  rw [hr.moment, hr.deficit, ← mul_assoc, show (1 + 2 / (n:ℝ)) * n = n + 2 by
    field_simp, ← avg_mul, ← avg_sub, div_eq_inv_mul, ← avg_mul]
  apply avg_mono
  intro i
  obtain ⟨hc,⟨k,hk⟩,hb,hw⟩ := hd i
  linarith only [facegap h hC hc hk hb hw]

/-- The quantitative comparison in fitted coordinates, with actual
volume, second moment, covariance and entropy. -/
theorem comparison (hK : Body K) (h : Small n δ) (hC : 0 < C)
    (hd : ∀ i, FaceData δ C (f i)) (hr : RadialIdentities K f) :
    n * avg (fun i => L (f i)) / 8 ≤ gap (unif K) ∧
    vol (K ∆ cube n) / vol (cube n) ≤ 16*C * gap (unif K) := by
  have hL : 0 ≤ avg (fun i => L (f i)) :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hd i).weights.nonneg hC) (Nat.cast_nonneg _)
  have hv : 1 - a K ≤ 2 := by
    rw [hr.volume]
    apply le_trans _ (avg_const h.n_pos 2).le
    exact avg_mono (fun i => radius_mean h (hd i).lipschitz.choose_spec.continuous (hd i).bound)
  have hg := signed_to_gap hK h.dim hL hv (average_signed h hC hd hr)
  refine ⟨hg, ?_⟩
  rw [hr.deviation]
  have hm := avg_mono (fun i => deviation_mean h (hd i).lipschitz.choose_spec.continuous
    (hd i).bound (hd i).weights)
  rw [avg_mul] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hg hC.le]

theorem comparison_image (hK : Body K) (A : Frame n) (h : Small n δ) (hC : 0 < C)
    (hd : ∀ i, FaceData δ C (f i)) (hr : RadialIdentities (A.symm '' K) f) :
    n * avg (fun i => L (f i)) / 8 ≤ gap (unif K) ∧
    vol (K ∆ (A '' cube n)) / vol (A '' cube n) ≤ 16*C * gap (unif K) := by
  have hg := comparison (hK.frame A.symm) h hC hd hr
  rw [gap_image hK] at hg
  have he := symmDiff_ratio_image A (A.symm '' K) (cube n)
  rw [show A '' (A.symm '' K) = K by simp [Set.image_image]] at he
  rwa [he]

end RadialGap
end CubeLocal
