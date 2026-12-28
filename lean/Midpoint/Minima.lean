-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LensBox
public import Midpoint.Erosion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology ENNReal

namespace Midpoint

variable {n : ℕ} {K H : Set (Space n)}

theorem lens_full_ae (hK : Body K) :
    ∀ᵐ s ∂midLaw K, Body (lens K s) ∧ 0 < vol (lens K s) ∧
      0 < (cov (unif (lens K s))).det := by
  filter_upwards [midLaw_interior hK] with s hs
  have h := body_lens hK hs
  exact ⟨h, h.vol_pos, (RadialGap.cov_posDef h).det_pos⟩

/-- Assigning zero to empty or lower-dimensional fibers leaves the expectation unchanged. -/
theorem meanG_zero_fibers (hK : Body K) :
    meanG K = ∫ s, if vol (lens K s) = 0 then 0 else G (lens K s) ∂midLaw K := by
  apply integral_congr_ae
  filter_upwards [lens_full_ae hK] with s hs
  exact (ite_eq_right hs.2.1.ne').symm

theorem G_min_nonpos (hm : minimizer K) : G K ≤ 0 := by
  have hc : parallelotope (cube n) := ⟨LinearEquiv.refl ℝ _, (image_id' _).symm⟩
  exact (hm.2 _ (cube_body n)).trans_eq (G_parallelotope hc)

theorem G_min_le_mean (hm : minimizer K)
    (hi : Integrable (fun s => G (lens K s)) (midLaw K)) : G K ≤ meanG K := by
  let := midLaw_prob hm.1
  have hle : (fun _ => G K) ≤ᵐ[midLaw K] fun s => G (lens K s) := by
    filter_upwards [lens_full_ae hm.1] with s hs
    exact hm.2 _ hs.1
  simpa [meanG] using integral_mono_ae (integrable_const (G K)) hi hle

theorem min_equalities (hm : minimizer K) (hs : 0 ≤ deficit K)
    (hi : Integrable (fun s => G (lens K s)) (midLaw K)) :
    G K = 0 ∧ meanG K = 0 ∧ deficit K = 0 := by
  have h := G_min_le_mean hm hi
  have h' := G_min_nonpos hm
  unfold deficit at *
  exact ⟨by linarith, by linarith, by linarith⟩

theorem min_lens_ae (hm : minimizer K) (hs : 0 ≤ deficit K)
    (hi : Integrable (fun s => G (lens K s)) (midLaw K)) :
    ∀ᵐ s ∂midLaw K, G (lens K s) = 0 := by
  obtain ⟨hg, he, _⟩ := min_equalities hm hs hi
  have hnon : 0 ≤ᵐ[midLaw K] fun s => G (lens K s) := by
    filter_upwards [lens_full_ae hm.1] with s h
    exact hg.ge.trans (hm.2 _ h.1)
  exact (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp he

theorem min_lens (hm : minimizer K) (hs : 0 ≤ deficit K)
    (hi : Integrable (fun s => G (lens K s)) (midLaw K))
    (hc : ContinuousOn (fun s => G (lens K s)) (interior K))
    {s : Space n} (hs' : s ∈ interior K) : minimizer (lens K s) := by
  have he : G (lens K s) = 0 := by
    by_contra hn
    let U := {t : Space n | G (lens K t) ≠ 0}
    have hu : U ∈ 𝓝 s := (hc.continuousAt (isOpen_interior.mem_nhds hs'))
      (isOpen_ne.mem_nhds hn)
    obtain ⟨O, ho, hop, hso⟩ := mem_nhds_iff.mp hu
    have hpos := midLaw_open hm.1 O hop ⟨s, hso, hs'⟩
    have hz : midLaw K U = 0 := ae_iff.mp (min_lens_ae hm hs hi)
    exact hpos.ne' (measure_mono_null ho hz)
  refine ⟨body_lens hm.1 hs', fun J hJ => ?_⟩
  rw [he, ← (min_equalities hm hs hi).1]
  exact hm.2 _ hJ

theorem min_dilate (hm : minimizer K) {r : ℝ} (hr : 0 < r) :
    minimizer (dilate r K) := by
  let A : Frame n :=
    { toFun := fun x => r • x
      invFun := fun x => r⁻¹ • x
      left_inv := inv_smul_smul₀ hr.ne'
      right_inv := smul_inv_smul₀ hr.ne'
      map_add' := smul_add r
      map_smul' := fun c x => smul_comm _ c x }
  change minimizer (A '' K)
  refine ⟨hm.1.frame A, fun J hJ => ?_⟩
  rw [G_linear hm.1]
  exact hm.2 _ hJ

/-- The comparison is required only at minimizers. -/
def WeakComparison (n : ℕ) : Prop :=
  ∀ K : Set (Space n), minimizer K → 0 ≤ deficit K

def LensIntegrability (n : ℕ) : Prop :=
  ∀ K : Set (Space n), Body K → Integrable (fun s => G (lens K s)) (midLaw K)

def LensContinuity (n : ℕ) : Prop :=
  ∀ K : Set (Space n), Body K → ContinuousOn (fun s => G (lens K s)) (interior K)

def BodyContinuity (n : ℕ) : Prop :=
  ∀ K : Set (Space n), Body K → ∀ P : ℕ → Set (Space n), (∀ j, Body (P j)) →
    Tendsto (fun j => Metric.hausdorffDist (P j) K) atTop (𝓝 0) →
    Tendsto (fun j => G (P j)) atTop (𝓝 (G K))

theorem min_descendant (hw : WeakComparison n) (hi : LensIntegrability n)
    (hc : LensContinuity n) (hm : minimizer K) (hd : Descendant K H) : minimizer H := by
  induction hd with
  | start => exact hm
  | step _ hs ih => exact min_lens ih (hw _ ih) (hi _ ih.1) (hc _ ih.1) hs

theorem min_closure (hw : WeakComparison n) (hi : LensIntegrability n)
    (hc : LensContinuity n) (hg : BodyContinuity n)
    (hm : minimizer K) (hh : Body H) (hd : inDilateClosure K H) : minimizer H := by
  have hex (j : ℕ) := hd (1/((j:ℝ)+1)) (by positivity)
  choose P r hP hr ht using hex
  have hmin (j : ℕ) : minimizer (dilate (r j) (P j)) :=
    min_dilate (min_descendant hw hi hc hm (hP j)) (hr j)
  have hg' := hg H hh _ (fun j => (hmin j).1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => Metric.hausdorffDist_nonneg)
      (fun j => by rw [Metric.hausdorffDist_comm]; exact (ht j).le))
  exact ⟨hh, fun J hJ => le_of_tendsto hg' (Eventually.of_forall fun j => (hmin j).2 J hJ)⟩

end Midpoint
