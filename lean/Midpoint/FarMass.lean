-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LengthClasses

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)} {a δ : ℝ}

def tinyLength (K : Set (Space n)) (i : Fin n) := {x | 0 < B K i x ∧ B K i x < 1/2}
def shortSide (K : Set (Space n)) (i : Fin n) (δ : ℝ) := {x | 0 < B K i x ∧ B K i x < 1-δ}

theorem tinyLength_meas (hK : Inside K) (i : Fin n) : MeasurableSet (tinyLength K i) :=
  (measurableSet_lt measurable_const (B_meas hK.body i)).inter
    (measurableSet_lt (B_meas hK.body i) measurable_const)

theorem shortSide_meas (hK : Inside K) (i : Fin n) (δ : ℝ) : MeasurableSet (shortSide K i δ) :=
  (measurableSet_lt measurable_const (B_meas hK.body i)).inter
    (measurableSet_lt (B_meas hK.body i) measurable_const)

theorem tinyLength_le (hK : Inside K) (i : Fin n) (hp : loss K ≤ 1/4)
    (ha : a ≤ 1/4) (hd : δ ≤ 1/4) :
    (Face.μ n).real (tinyLength K i) ≤ 256 * farWeight K i a δ := by
  have h : (1/64:ℝ)*(Face.μ n).real {x | 1/4 ≤ B K i x ∧ B K i x < 1/2} ≤ farWeight K i a δ := by
    have hf := farCube_unit hK i a δ
    refine subcost hf.int hf.lo ((measurableSet_le measurable_const (B_meas hK.body i)).inter
      (measurableSet_lt (B_meas hK.body i) measurable_const)) ?_
    intro x hx
    change 1/4 ≤ B K i x ∧ B K i x < 1/2 at hx
    rw [farCube,indicator_of_mem (show B K i x ∈ Ico a (1-δ) from
      ⟨ha.trans hx.1,by linarith [hx.2]⟩)]
    exact le_trans (by norm_num : (1:ℝ)/64 ≤ (1/4:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) hx.1 3)
  unfold tinyLength
  linarith only [h,very_short hK hp i]

theorem shortSide_le (hK : Inside K) (i : Fin n) (hp : loss K ≤ 1/4)
    (ha : a ≤ 1/4) (hd : δ ≤ 1/4) :
    (Face.μ n).real (shortSide K i δ) ≤ 264 * farWeight K i a δ := by
  let T := {x | 1/2 ≤ B K i x ∧ B K i x < 1-δ}
  have h : (1/8:ℝ)*(Face.μ n).real T ≤ farWeight K i a δ := by
    have hf := farCube_unit hK i a δ
    refine subcost hf.int hf.lo ((measurableSet_le measurable_const (B_meas hK.body i)).inter
      (measurableSet_lt (B_meas hK.body i) measurable_const)) ?_
    intro x hx
    change 1/2 ≤ B K i x ∧ B K i x < 1-δ at hx
    rw [farCube,indicator_of_mem (show B K i x ∈ Ico a (1-δ) from
      ⟨by linarith [hx.1],hx.2⟩)]
    exact le_trans (by norm_num : (1:ℝ)/8 ≤ (1/2:ℝ)^3)
      (pow_le_pow_left₀ (by norm_num) hx.1 3)
  have hs : shortSide K i δ ⊆ tinyLength K i ∪ T := by
    intro x hx
    rcases lt_or_ge (B K i x) (1/2) with hb|hb
    · exact Or.inl ⟨hx.1,hb⟩
    exact Or.inr ⟨hb,hx.2⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (by linarith only [h,tinyLength_le hK i hp ha hd]))

theorem farPenalty_bound (hK : Inside K) (i : Fin n) (hp : loss K ≤ 1/4)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hd : δ ≤ 1/4) :
    farPenalty K i a δ ≤ 528 * farWeight K i a δ := by
  let S := shortSide K i δ
  have h : farPenalty K i a δ ≤ ∫ x, S.indicator (fun _ => (2:ℝ)) x ∂Face.μ n := by
    apply integral_mono (farLog_int hK i a δ) ((integrable_const _).indicator (shortSide_meas hK i δ))
    intro x
    change farLog a δ (B K i x) ≤ S.indicator (fun _ => (2:ℝ)) x
    by_cases hx : B K i x ∈ Ico a (1-δ)
    · rw [indicator_of_mem (show x ∈ S from ⟨ha.1.trans_le hx.1,hx.2⟩)]
      exact (farLog_bounds (hK.range i x) a δ).2
    rw [farLog,indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => by norm_num) _
  rw [integral_indicator (shortSide_meas hK i δ),setIntegral_const,smul_eq_mul] at h
  linarith only [h,shortSide_le hK i hp ha.2 hd]

end Midpoint
