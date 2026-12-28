-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.PivotDiagonal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n k b : ℕ} {ι : Type} [Fintype ι] (E : EventList n ι)

def EventList.body := cube n ∩ E.whole
def EventList.sectionSet (J : Finset ι) (s : Space n) := cube n ∩ E.accepted J s

theorem EventList.body_sub : E.body ⊆ cube n := inter_subset_left

theorem EventList.body_mass : (Face.μ n).real E.body = E.mass Finset.univ := by
  have h : E.body =ᵐ[Face.μ n] E.whole := by
    filter_upwards [Face.ae_cube n] with x hx; simp [EventList.body,hx]
  exact congrArg ENNReal.toReal (measure_congr h)

omit [Fintype ι] in
theorem EventList.section_mass (J : Finset ι) (s : Space n) :
    (Face.μ n).real (E.sectionSet J s) = E.chance J s := by
  have he : E.sectionSet J s =ᵐ[Face.μ n] E.accepted J s := by
    filter_upwards [Face.ae_cube n] with z hz; simp [sectionSet,hz]
  exact congrArg ENNReal.toReal (measure_congr he)

theorem EventList.section_whole {s : Space n} (hs : ∀ i, |s i| < 1) :
    E.sectionSet Finset.univ s = insideFiber E.body s := by
  ext z
  by_cases hz : z ∈ cube n
  · obtain ⟨h₁,h₂⟩ := cube_endpoints hs hz
    simp [sectionSet,insideFiber,hz,fiber,accepted,EventList.body,whole,cubePair,h₁,h₂]
  simp [sectionSet,insideFiber,hz]

theorem EventList.chance_full {s : Space n} (hs : ∀ i, |s i| < 1) :
    E.chance Finset.univ s = R₂ E.body s := by
  rw [← E.section_mass,E.section_whole hs,insideFiber_mass]

theorem EventList.free_extension {s : Space n} (hs : ∀ i, |s i| < 1)
    (hb : Body (insideFiber E.body s)) (i : Fin n) :
    FreeExtension (insideFiber E.body s) (E.sectionSet (E.off {i}) s) i := by
  refine ⟨hb,?_,inter_subset_left,(cube_body n).compact.measurableSet.inter
    (E.accepted_meas _ _),?_⟩
  · rw [← E.section_whole hs]
    exact fun _ hz => ⟨hz.1,E.accepted_anti (Finset.subset_univ _) s hz.2⟩
  intro z hz t ht
  have hu : Function.update z i t ∈ cube n := by
    refine cube_mem.mpr fun j => ?_
    by_cases h : j=i
    · simpa [h] using abs_le.mpr ht
    simpa [h] using cube_mem.mp hz j
  simp only [sectionSet,mem_inter_iff,hz,hu,true_and]
  exact E.accepted_uses _ s _ _ fun j hj =>
    Function.update_of_ne (show j ≠ i from fun he => E.free_coord i (he ▸ hj)) _ _

def EventList.sectionError (i : Fin n) :=
  E.dropCost (E.off {i}) Finset.univ

theorem EventList.sectionError_int (i : Fin n) :
    Integrable (E.sectionError i) (centers n) :=
  (E.cost_unit (Finset.subset_univ _)).int

theorem EventList.bound_point (hK : Body E.body) :
    ∀ᵐ s ∂centers n, weightedG E.body s ≤ fiberScore E.body s +
    2*(mulLog (E.chance Finset.univ s) + (1-E.chance Finset.univ s)) +
      12000200*(∑ i, E.sectionError i s) := by
  filter_upwards [center_ae,positive_fiber_ae hK E.body_sub] with s hs hl
  by_cases h : R₂ E.body s = 0
  · have hp : 0 ≤ ∑ i, E.sectionError i s :=
      Finset.sum_nonneg fun i _ => (E.cost_unit (Finset.subset_univ _)).lo s
    rw [E.chance_full hs,weightedG,fiberScore_empty hK s h,h,mulLog]
    linarith
  obtain ⟨hb,he⟩ := fiber_rescale hK E.body_sub (hl h)
  have hi : Body (insideFiber E.body s) := hb
  have hd := delta_free hi inter_subset_left (fun i => E.free_extension hs hi i)
  simp only [ratioMass,E.section_mass,insideFiber_mass] at hd
  have hw := weighted_identity hi inter_subset_left
  rw [show 1-loss (insideFiber E.body s) = R₂ E.body s from
    (mass_loss hi inter_subset_left).symm.trans (insideFiber_mass _ _)] at hw
  have hr : loss (insideFiber E.body s) = 1-R₂ E.body s :=
    (rejected_eq hK s).symm
  rw [hr] at hw
  simp only [sectionError,dropCost,drop,E.chance_full hs]
  rw [weightedG,he,fiberScore,mulLog]
  unfold insideFiber at hd hw
  linarith only [hd,hw]

variable {E}

theorem SparseRegime.sectionError_bound (h : SparseRegime E k b) (i : Fin n) :
    (∫ s, E.sectionError i s ∂centers n) ≤ (2*E.mass Finset.univ)^2*E.lineExpense i := by
  have hp := h.mass (E.off {i})
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hp.le (h.line_mass i) 2)
    (E.expense_nonneg (Finset.subset_univ (E.off {i}))))
  change _ ≤ E.mass (E.off {i})^2 * E.expense (E.off {i}) Finset.univ
  rw [EventList.expense,mul_div_cancel₀ _ (pow_pos hp _).ne']
  exact le_rfl

end Midpoint
