-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PairAccounting

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {a δ : ℝ}

theorem long_mean_scalar {b m : ℝ} (hb : b ∈ Icc (0:ℝ) 1)
    (hm : m ∈ Icc (0:ℝ) 1) (δ t : ℝ) :
    0 ≤ (1-b + (1-nearMark δ b)) * (t*t) +
      2*(longDev δ m b - (b^2-m*b))*t + (longDev δ m b^2 + tinyMark δ b) := by
  by_cases h : 1-δ ≤ b
  · have hh : tinyMark δ b = 0 := ite_eq_right fun hx => h.not_gt hx.2
    rw [hh,nearMark,ite_eq_left h,longDev,ite_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg (t+(b-m))),
      mul_nonneg hb.1 (sq_nonneg (b-m))]
  rw [nearMark,ite_eq_right h,longDev,ite_eq_right h]
  rcases hb.1.eq_or_lt with he|hp
  · rw [← he]
    have ht : tinyMark δ 0 = 0 := ite_eq_right fun hh => hh.1.false
    rw [ht]
    nlinarith only [sq_nonneg t]
  rw [tinyMark,ite_eq_left (show 0 < b ∧ b < 1-δ from ⟨hp,lt_of_not_ge h⟩)]
  have hh : |b*(b-m)| ≤ 1 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb.2).trans
      (abs_le.mpr ⟨by linarith [hm.2],by linarith [hm.1,hb.2]⟩)
  linarith only [sq_nonneg (t-b*(b-m)), (sq_le_one_iff_abs_le_one _).mpr hh,
    mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg t)]

theorem longMean_sq (hK : Inside K) (i : Fin n) (δ : ℝ) :
    longMean K i δ ^ 2 ≤ (loss K + shortProb K i δ) *
      (nearVar K i δ + (Face.μ n).real (shortSide K i δ)) := by
  have hb := B_unit hK i
  have h₀ : Expected (Face.μ n) (fun x => 1-B K i x) (loss K) :=
    ⟨hb.compl.int,B_complement hK i⟩
  have h₁ : Expected (Face.μ n) (B K i) (1-loss K) := ⟨hb.int,B_mean hK i⟩
  have h₂ : Expected (Face.μ n) (fun x => B K i x^2) ((1-loss K)*meanLength K i) :=
    ⟨(hb.natpow 2).int,length_mean_sq hK i⟩
  have hZ : Expected (Face.μ n) (longZ K i δ) (longMean K i δ) :=
    (longDev_bdd hb (meanLength_mem hK i) δ).expect
  have hN : Expected (Face.μ n) (fun x => longZ K i δ x ^ 2) (nearVar K i δ) :=
    (longDev_sq_unit hK i δ).bdd.expect
  have hj := h₀.add (shortProb_mean hK i δ)
  have hh := hZ.sub (h₂.sub (h₁.scale (meanLength K i)))
  rw [mul_comm (meanLength K i),sub_self,sub_zero] at hh
  have hu := hN.add (tinyMark_mean hK i δ)
  have he (t : ℝ) :
      0 ≤ (loss K + shortProb K i δ)*(t*t) + (2*longMean K i δ)*t +
        (nearVar K i δ + (Face.μ n).real (shortSide K i δ)) := by
    have ht := ((hj.scale (t*t)).add (hh.scale (2*t))).add hu
    rw [mul_comm (loss K + _),show (2*longMean K i δ)*t = (2*t)*longMean K i δ by ring,← ht.2]
    apply integral_nonneg
    intro x
    change 0 ≤ (t*t)*(1-B K i x + (1-nearMark δ (B K i x))) +
      (2*t)*(longDev δ (meanLength K i) (B K i x) - (B K i x^2-meanLength K i*B K i x)) +
      (longDev δ (meanLength K i) (B K i x)^2 + tinyMark δ (B K i x))
    linarith only [long_mean_scalar (hK.range i x) (meanLength_mem hK i) δ t]
  have h := discrim_le_zero he
  unfold discrim at h
  linarith only [h]

end Midpoint
