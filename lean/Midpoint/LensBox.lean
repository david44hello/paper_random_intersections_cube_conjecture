-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Examples
public import Midpoint.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
open scoped Topology
namespace Midpoint

variable {n : ℕ}

theorem lens_linear (A : Frame n) (K : Set (Space n)) (s : Space n) :
    lens (A '' K) (A s) = A '' lens K s := by
  ext x
  obtain ⟨x, rfl⟩ := A.surjective x
  simp only [lens, mem_ofPred_eq, ← map_add, ← map_sub, A.injective.mem_set_image]

theorem interior_cube_strict {s : Space n} (hs : s ∈ interior (cube n)) (i : Fin n) :
    |s i| < 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs)
  let u : Space n := fun _ => ε/2
  have hu : ‖u‖ < ε := by
    rw [pi_norm_lt_iff hε]
    intro j
    change ‖ε/2‖ < ε
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hp : s + u ∈ cube n := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
  have hm : s - u ∈ cube n := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hu)
  have h₁ : -1 ≤ s i - ε/2 := hm.1 i
  have h₂ : s i + ε/2 ≤ 1 := hp.2 i
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem mem_lens_cube_iff (s x : Space n) :
    x ∈ lens (cube n) s ↔ ∀ i, |x i| ≤ 1 - |s i| := by
  simp only [lens, mem_ofPred_eq, cube_mem, Pi.add_apply, Pi.sub_apply, abs_le]
  constructor
  · rintro ⟨hp, hm⟩ i
    rcases le_total 0 (s i) with h | h
    · rw [abs_of_nonneg h]; constructor <;> linarith [hp i, hm i]
    · rw [abs_of_nonpos h]; constructor <;> linarith [hp i, hm i]
  · intro h
    constructor <;> intro i <;> constructor <;>
      linarith [h i, le_abs_self (s i), neg_le_abs (s i)]

def diagonal (r : Space n) (hr : ∀ i, 0 < r i) : Frame n where
  toFun x i := r i * x i
  invFun x i := x i / r i
  left_inv x := by ext i; exact mul_div_cancel_left₀ _ (hr i).ne'
  right_inv x := by ext i; exact mul_div_cancel₀ _ (hr i).ne'
  map_add' x y := by ext i; exact mul_add _ _ _
  map_smul' c x := by ext i; exact mul_left_comm _ _ _

theorem lens_cube {s : Space n} (hs : s ∈ interior (cube n)) :
    parallelotope (lens (cube n) s) := by
  let r := fun i => 1 - |s i|
  have hr : ∀ i, 0 < r i := fun i => sub_pos.mpr (interior_cube_strict hs i)
  refine ⟨diagonal r hr, ?_⟩
  ext x
  obtain ⟨x, rfl⟩ := (diagonal r hr).surjective x
  rw [mem_lens_cube_iff, (diagonal r hr).injective.mem_set_image, cube_mem]
  apply forall_congr'
  intro i
  change |r i * x i| ≤ r i ↔ _
  rw [abs_mul, abs_of_pos (hr i)]
  simpa using (mul_le_mul_iff_right₀ (hr i) : r i * |x i| ≤ r i * 1 ↔ |x i| ≤ 1)

theorem lens_parallelotope {K : Set (Space n)} (h : parallelotope K)
    {s : Space n} (hs : s ∈ interior K) : parallelotope (lens K s) := by
  obtain ⟨A, rfl⟩ := h
  have he : A '' interior (cube n) = interior (A '' cube n) :=
    A.toContinuousLinearEquiv.toHomeomorph.image_interior _
  rw [← he] at hs
  obtain ⟨y, hy, rfl⟩ := hs
  obtain ⟨B, hb⟩ := lens_cube hy
  rw [lens_linear, hb, image_image]
  exact ⟨B.trans A, rfl⟩

theorem deficit_parallelotope {K : Set (Space n)} (h : parallelotope K) :
    deficit K = 0 := by
  have hK : Body K := by
    obtain ⟨A, rfl⟩ := h
    exact (cube_body n).frame A
  have hmean : meanG K = 0 := by
    have he : (fun s => G (lens K s)) =ᵐ[midLaw K] fun _ => (0 : ℝ) := by
      filter_upwards [midLaw_interior hK] with s hs
      exact G_parallelotope (lens_parallelotope h hs)
    rw [meanG, integral_congr_ae he, integral_zero]
  rw [deficit, G_parallelotope h, hmean]
  ring

theorem rigidity_forward {n : ℕ}
    (h : ∀ K : Set (Space n), Body K → 0 ≤ G K ∧ (G K = 0 ↔ parallelotope K))
    (K : Set (Space n)) (hK : minimizer K) : 0 ≤ deficit K := by
  have hc : parallelotope (cube n) := ⟨LinearEquiv.refl ℝ _, (image_id' _).symm⟩
  have he := le_antisymm ((hK.2 _ (cube_body n)).trans_eq (G_parallelotope hc)) (h K hK.1).1
  exact (deficit_parallelotope ((h K hK.1).2.mp he)).ge

end Midpoint
