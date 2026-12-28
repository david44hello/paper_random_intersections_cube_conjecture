-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Pivot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

def insideFiber (K : Set (Space n)) (s : Space n) := cube n ∩ fiber K s

theorem insideFiber_meas (hK : Body K) (s : Space n) : MeasurableSet (insideFiber K s) :=
  (cube_body n).compact.measurableSet.inter (fiber_meas hK s)

theorem insideFiber_mass (K : Set (Space n)) (s : Space n) :
    (Face.μ n).real (insideFiber K s) = R₂ K s := by
  have he : insideFiber K s =ᵐ[Face.μ n] fiber K s := by
    filter_upwards [Face.ae_cube n] with z hz
    simp [insideFiber,hz]
  rw [Measure.real,measure_congr he]
  exact fiber_mass K s

theorem fiber_line_meas (hK : Body K) (i : Fin n) :
    Measurable (fun p : Space n × Space n => retention (insideFiber K p.1) i p.2) := by
  let q := fun p : (Space n × Space n) × ℝ => Function.update p.1.2 i p.2
  have hm : Measurable q := measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd)
  have ht : Measurable (fun p : (Space n × Space n) × ℝ => cubePair (p.1.1,q p)) :=
    cubePair_cont.measurable.comp (measurable_fst.fst.prodMk hm)
  have hc := (cube_body n).compact.measurableSet.preimage hm
  have hk := (hK.compact.measurableSet.prod hK.compact.measurableSet).preimage ht
  exact real_section (hc.inter hk)

theorem lineCube_meas (hK : Body K) (i : Fin n) :
    Measurable (fun s => lineCube (insideFiber K s) i) :=
  ((fiber_line_meas hK i).pow_const (3:ℕ)).stronglyMeasurable.integral_prod_right'.measurable

def fiberPivot (K : Set (Space n)) (i : Fin n) (s : Space n) :=
  R₂ K s * pivotLog (insideFiber K s) i

theorem fiberPivot_meas (hK : Body K) (i : Fin n) : Measurable (fiberPivot K i) := by
  unfold fiberPivot pivotLog
  simp_rw [insideFiber_mass]
  exact (R₂_unit hK).meas.mul ((lineCube_meas hK i).div (R₂_unit hK).meas).log

theorem fiberPivot_bound (hK : Body K) (i : Fin n) (s : Space n) :
    |fiberPivot K i s| ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := lineCube_bounds (insideFiber_meas hK s) i
  rw [insideFiber_mass] at h₁ h₂
  rw [fiberPivot,pivotLog,insideFiber_mass]
  rcases (R₂_unit hK).lo s |>.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,abs_zero]; norm_num
  have hl : (R₂ K s)^2 ≤ lineCube (insideFiber K s) i / R₂ K s := by
    rw [le_div_iff₀ hp,← pow_succ]; exact h₁
  have hu := Real.log_nonpos ((sq_nonneg _).trans hl) ((div_le_one hp).mpr h₂)
  have hb := Real.log_le_log (pow_pos hp _) hl
  rw [Real.log_pow] at hb
  push_cast at hb
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at h
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hu)]
  linarith [mul_le_mul_of_nonneg_left hb hp.le]

theorem fiberPivot_int (hK : Body K) (i : Fin n) : Integrable (fiberPivot K i) (centers n) :=
  bound_int (fiberPivot_meas hK i) (fiberPivot_bound hK i)

theorem weighted_pivot_bound (hK : Body K) (hq : K ⊆ cube n) :
    ∀ᵐ s ∂centers n, weightedG K s ≤ 2*mulLog (R₂ K s) - ∑ i, fiberPivot K i s := by
  filter_upwards [positive_fiber_ae hK hq] with s hs
  rcases ((R₂_unit hK).lo s).eq_or_lt with hz|hp
  · simp [weightedG,mulLog,fiberPivot,← hz]
  have hi := insideFiber_meas hK s
  have hm : 0 < (Face.μ n).real (insideFiber K s) := by rwa [insideFiber_mass]
  have ht := logdet_pivots hi hm
  obtain ⟨hb,he⟩ := fiber_rescale hK hq (hs hp.ne')
  have hg : G (lens K s) = 2 * Real.log (R₂ K s) - Real.log (eventMatrix (insideFiber K s)).det := by
    rw [he,← insideFiber_mass]
    exact G_event hb inter_subset_left
  rw [weightedG,hg,mulLog]
  simp only [fiberPivot,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

theorem pivot_average (hn : 0 < n) (hK : Body K) (hq : K ⊆ cube n) :
    (1-loss K)^2 * meanG K ≤ 2*logMoment (R₂ K) 0 -
      ∑ i, ∫ s, fiberPivot K i s ∂centers n := by
  obtain ⟨hi,he⟩ := weightedG_avg hn hK hq
  obtain ⟨C,hC⟩ := mulLog_shift_bound 0
  have hr := R₂_unit hK
  have hj : Integrable (fun s => mulLog (R₂ K s)) (centers n) := by
    apply bound_int (mulLog_cont.measurable.comp hr.meas) (C := C)
    exact fun s => by simpa using hC _ ⟨hr.lo s,hr.hi s⟩
  have hk := integrable_finsetSum Finset.univ (fun i _ => fiberPivot_int hK i)
  simp only [logMoment,add_zero]
  rw [← he,← integral_finsetSum _ (fun i _ => fiberPivot_int hK i),
    ← integral_const_mul,← integral_sub (hj.const_mul _) hk]
  exact integral_mono_ae hi ((hj.const_mul _).sub hk) (weighted_pivot_bound hK hq)

/-- Lower bound contributed by coordinate i, with the two powers of
the retained mass removed. -/
def conditionalGain (K : Set (Space n)) (i : Fin n) :=
  ((∫ s, fiberPivot K i s ∂centers n) - 2*(logMoment (R₂ K) 0 -
    logMoment (lineMean (R₂ K) i) 0))/(1-loss K)^2 - 2*pivotLog K i

theorem deficit_decomposition (hn : 2 ≤ n) (hK : Inside K) :
    ∑ i, conditionalGain K i ≤ deficit K := by
  have hd := sub_pos.mpr (loss_lt_one hK.body)
  have h₁ := pivot_average (by omega : 0 < n) hK.body hK.sub
  have h₂ := R₂_entropy hK.body hK.sub
  rw [mulLog,Real.log_pow] at h₂
  push_cast at h₂
  unfold conditionalGain
  rw [Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,deficit,inside_G hK,sub_le_iff_le_add,
    div_le_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end Midpoint
