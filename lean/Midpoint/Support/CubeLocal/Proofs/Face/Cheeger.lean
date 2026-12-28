-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Ramp

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

open Band
variable {s : Finset ℝ} {F G : Space n → ℝ}

theorem Controlled.nonneg (hd : Controlled s F G) : ∀ᵐ x ∂μ n, 0 ≤ G x := by
  filter_upwards [ae_grid s] with x hx
  obtain ⟨d,_,hl⟩ := hd x hx
  exact (len_nn _).trans hl

theorem Center.band (hm : Center (fun _ => 1) F) (hc : Continuous F)
    {h a : ℝ} (hp : 0 < h) (ha : 0 ≤ a) :
    Center (fun _ => 1) (fun x => ramp h (F x - a)) := by
  intro b
  have hh := hm b
  simp only [one_mul] at hh ⊢
  let H := fun x => ramp h (F x - a)
  have hH : Continuous H := by unfold H; fun_prop
  have hl := mono (F := fun x => |F x - b| + |H x|) (G := fun x => |F x| + |H x - b|)
    (by fun_prop) (by fun_prop) (by
      intro x _
      have he : |F x - H x| + |H x| = |F x| := contraction hp ha (F x)
      linarith [abs_sub_le (F x) (H x) b])
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),
    integral_add (int (by fun_prop)) (int (by fun_prop))] at hl
  change (∫ x, |H x| ∂μ n) ≤ (∫ x, |H x - b| ∂μ n)
  linarith

theorem Controlled.band (hd : Controlled s F G) (h a : ℝ) :
    Controlled s (fun x => ramp h (F x - a)) (fun x => speed h (F x - a) * G x) := by
  intro x hx
  obtain ⟨d,h₁,h₂⟩ := hd x hx
  refine ⟨fun i => speed h (F x-a) * d i, fun i => ?_, ?_⟩
  · have ht := h₁ i
    unfold Part at *
    simpa only [line_zero,Function.comp_def] using!
      (dramp h (F (line x i 0)-a)).comp 0 (ht.sub_const a)
  · rw [len_mul,abs_of_nonneg (sn _ _)]
    exact mul_le_mul_of_nonneg_left h₂ (sn _ _)

def posCost (F G : Space n → ℝ) := {x | 0 < F x}.indicator G

theorem int_cost (hc : Continuous F) (hi : Integrable G (μ n)) : Integrable (posCost F G) (μ n) :=
  hi.indicator (isOpen_lt continuous_const hc).measurableSet

end Face
end CubeLocal
