-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.ProjectedLength

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n : ℕ} {K : Set (Space n)}

/-- All lengths in this argument are the original section half-lengths. -/
def longDev (δ m b : ℝ) := if 1-δ ≤ b then b-m else 0
def farCube (a δ b : ℝ) := (Ico a (1-δ)).indicator (fun u => u^3) b
def farLog (a δ b : ℝ) := (Ico a (1-δ)).indicator (fun u => u*remainder (u^2)) b

def nearVar (K : Set (Space n)) (i : Fin n) (δ : ℝ) :=
  ∫ x, longDev δ (meanLength K i) (B K i x)^2 ∂Face.μ n

def farWeight (K : Set (Space n)) (i : Fin n) (a δ : ℝ) :=
  ∫ x, farCube a δ (B K i x) ∂Face.μ n

def farPenalty (K : Set (Space n)) (i : Fin n) (a δ : ℝ) :=
  ∫ x, farLog a δ (B K i x) ∂Face.μ n

theorem nearVar_nonneg (K : Set (Space n)) (i : Fin n) (δ : ℝ) :
    0 ≤ nearVar K i δ := integral_nonneg fun _ => sq_nonneg _

theorem farCube_bounds {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (a δ : ℝ) :
    farCube a δ b ∈ Icc (0:ℝ) 1 := by
  by_cases h : b ∈ Ico a (1-δ)
  · rw [farCube,indicator_of_mem h]
    exact ⟨pow_nonneg hb.1 _,pow_le_one₀ hb.1 hb.2⟩
  simp [farCube,h]

theorem scalar_cost {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) :
    b * remainder (b^2) ∈ Icc 0 (2*D b) := by
  rcases hb.1.eq_or_lt with h|h
  · simp [← h]
  refine ⟨mul_nonneg h.le (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (pow_pos h 2))),?_⟩
  rw [remainder,Real.log_pow,D]
  push_cast
  linarith [mul_le_of_le_one_right h.le (pow_le_one₀ h.le hb.2 (n := 2))]

theorem farLog_bounds {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (a δ : ℝ) :
    farLog a δ b ∈ Icc (0:ℝ) 2 := by
  by_cases h : b ∈ Ico a (1-δ)
  · rw [farLog,indicator_of_mem h]
    have he := D_mono hb.1 hb.2 le_rfl
    rw [show D 1 = 1 by simp [D]] at he
    exact ⟨(scalar_cost hb).1,(scalar_cost hb).2.trans (by linarith)⟩
  simp [farLog,h]

theorem longDev_abs {b m : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) (δ) :
    |longDev δ m b| ≤ 1 := by
  unfold longDev
  split
  · exact abs_le.mpr ⟨by linarith [hb.1,hm.2],by linarith [hb.2,hm.1]⟩
  norm_num

@[fun_prop] theorem longDev_meas (δ m : ℝ) : Measurable (longDev δ m) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_id.sub_const _) measurable_const

@[fun_prop] theorem farCube_meas (a δ : ℝ) : Measurable (farCube a δ) :=
  (measurable_id.pow_const 3).indicator measurableSet_Ico

@[fun_prop] theorem farLog_meas (a δ : ℝ) : Measurable (farLog a δ) := by
  apply Measurable.indicator _ measurableSet_Ico
  unfold remainder
  fun_prop

theorem meanLength_mem (hK : Inside K) (i : Fin n) : meanLength K i ∈ Icc (0:ℝ) 1 :=
  ⟨(length_pos hK i).le,(meanLength_range hK i).2⟩

theorem farCube_unit (hK : Inside K) (i : Fin n) (a δ : ℝ) :
    UnitTest (fun x => farCube a δ (B K i x)) :=
  ⟨(farCube_meas _ _).comp (B_meas hK.body i),fun x => (farCube_bounds (hK.range i x) a δ).1,
    fun x => (farCube_bounds (hK.range i x) a δ).2⟩

theorem farLog_int (hK : Inside K) (i : Fin n) (a δ : ℝ) :
    Integrable (fun x => farLog a δ (B K i x)) (Face.μ n) := by
  apply bound_int ((farLog_meas _ _).comp (B_meas hK.body i)) (C := 2)
  intro x
  obtain ⟨h₀,h₁⟩ := farLog_bounds (hK.range i x) a δ
  exact (abs_of_nonneg h₀).trans_le h₁

theorem longDev_sq_unit (hK : Inside K) (i : Fin n) (δ : ℝ) :
    UnitTest (fun x => longDev δ (meanLength K i) (B K i x)^2) :=
  ⟨((longDev_meas _ _).comp (B_meas hK.body i)).pow_const _,fun _ => sq_nonneg _,
    fun x => (sq_le_one_iff_abs_le_one _).mpr (longDev_abs (hK.range i x) (meanLength_mem hK i) δ)⟩

theorem farWeight_nonneg (hK : Inside K) (i : Fin n) (a δ : ℝ) :
    0 ≤ farWeight K i a δ := integral_nonneg (farCube_unit hK i a δ).lo

end Midpoint
