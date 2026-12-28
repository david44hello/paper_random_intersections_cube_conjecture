-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.OuterBox

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ} {K Z : Set (Space n)}

def addSigns (v : Space n) (Z : Set (Space n)) : Set (Space n) :=
  (fun z => z + v) '' Z ∪ (fun z => z - v) '' Z

/-- Sums of independent choices of one of the two endpoints of each segment.
Some of the sums may be interior points of their convex hull. -/
inductive SignSums : Set (Space n) → Prop
  | start : SignSums {0}
  | step {Z : Set (Space n)} (v : Space n) : SignSums Z → SignSums (addSigns v Z)

theorem SignSums.nonempty (hz : SignSums Z) : Z.Nonempty := by
  induction hz with
  | start => exact singleton_nonempty _
  | step v _ ih => exact (ih.image _).mono subset_union_left

theorem SignSums.finite (hz : SignSums Z) : Z.Finite := by
  induction hz with
  | start => exact finite_singleton _
  | step v _ ih => exact (ih.image _).union (ih.image _)

theorem SignSums.symmetric (hz : SignSums Z) : ∀ z ∈ Z, -z ∈ Z := by
  induction hz with
  | start => simp
  | step v _ ih =>
    rintro _ (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
    · exact Or.inr ⟨-z, ih _ hz, by dsimp; abel⟩
    · exact Or.inl ⟨-z, ih _ hz, by dsimp; abel⟩

theorem SignSums.dilated (hz : SignSums Z) (t : ℝ) : SignSums (dilate t Z) := by
  induction hz with
  | start => simpa [dilate] using (SignSums.start (n := n))
  | step v _ ih =>
    simpa only [dilate, addSigns, image_union, image_image, smul_add, smul_sub] using
      SignSums.step (t • v) ih

theorem interior_neg (hk : Body K) {x : Space n} (hx : x ∈ interior K) :
    -x ∈ interior K := by
  rw [mem_interior_iff_mem_nhds]
  have ht : Tendsto (fun y : Space n => -y) (𝓝 (-x)) (𝓝 x) := by
    simpa using continuous_neg.tendsto (-x)
  filter_upwards [ht (mem_interior_iff_mem_nhds.mp hx)] with y hy
  simpa using hk.symm _ hy

theorem SignSums.descendant (hz : SignSums Z) (hk : Body K) (hs : Z ⊆ interior K) :
    Descendant K (erode K Z) := by
  induction hz generalizing K with
  | start =>
    rw [show erode K {0} = K by ext; simp [erode]]
    exact Descendant.start
  | @step W v hw ih =>
    have hpos (w) (h : w ∈ W) : w + v ∈ interior K := hs (.inl ⟨w,h,rfl⟩)
    have hneg (w) (h : w ∈ W) : w - v ∈ interior K := hs (.inr ⟨w,h,rfl⟩)
    obtain ⟨w, hw'⟩ := hw.nonempty
    have hv : v ∈ interior K := by
      have h := mid_mem hk.convex.interior (hpos w hw') (interior_neg hk (hneg w hw'))
      change (2:ℝ)⁻¹ • ((w + v) + -(w - v)) ∈ interior K at h
      rw [show (w+v) + -(w-v) = (2:ℝ) • v by rw [two_smul]; abel,
        inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h
      exact h
    have he : erode K (addSigns v W) = erode (lens K v) W := by
      ext x
      constructor
      · intro h z hz
        exact ⟨by rw [add_assoc]; exact h _ (.inl ⟨z,hz,rfl⟩),
          by rw [add_sub_assoc]; exact h _ (.inr ⟨z,hz,rfl⟩)⟩
      · rintro h _ (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
        · simpa only [add_assoc] using (h z hz).1
        · simpa only [add_sub_assoc] using (h z hz).2
    rw [he]
    exact (Descendant.start.step hv).trans
      (ih (body_lens hk hv) (fun z h => interior_lens (hpos z h) (hneg z h)))

variable {ι : Type*}

def signedSum (s : Finset ι) (g : ι → Space n) (σ : ι → Bool) : Space n :=
  ∑ i ∈ s, if σ i then g i else -g i

theorem signSums_range (g : ι → Space n) (s : Finset ι) :
    SignSums (range (signedSum s g)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show signedSum ∅ g = fun _ => 0 by funext; simp [signedSum], range_const]
    exact SignSums.start
  | @insert i s hi ih =>
    have hupdate (σ : ι → Bool) (b : Bool) :
        signedSum s g (Function.update σ i b) = signedSum s g σ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
    have hinsert (σ : ι → Bool) : signedSum (insert i s) g σ =
        signedSum s g σ + (if σ i then g i else -g i) := by
      rw [signedSum, Finset.sum_insert hi, add_comm]; rfl
    have he : range (signedSum (insert i s) g) = addSigns (g i) (range (signedSum s g)) := by
      ext x
      constructor
      · rintro ⟨σ,rfl⟩
        rw [hinsert]
        cases hσ : σ i
        · exact Or.inr ⟨_, mem_range_self σ, by simp [sub_eq_add_neg]⟩
        · exact Or.inl ⟨_, mem_range_self σ, by simp⟩
      · rintro (⟨_,⟨σ,rfl⟩,rfl⟩ | ⟨_,⟨σ,rfl⟩,rfl⟩)
        · exact ⟨Function.update σ i true, by simp [hinsert, hupdate]⟩
        · exact ⟨Function.update σ i false, by simp [hinsert, hupdate, sub_eq_add_neg]⟩
    rw [he]
    exact .step _ ih

end Midpoint
