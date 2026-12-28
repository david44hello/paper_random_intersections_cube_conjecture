-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Transport
public import Midpoint.Support.CubeLocal.Proofs.Face.Dual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

namespace MarginalMap
variable {w : ℝ → ℝ} {K : ℝ} (m : MarginalMap w K)

def density (i : Fin n) (x : Space n) := m.c * w (x i)

theorem cd (i : Fin n) : Continuous (m.density i) := continuous_const.mul
  (m.cw.comp (continuous_apply i))

theorem density_nn (i : Fin n) (x : Space n) : 0 ≤ m.density i x := mul_nonneg m.hc.le (m.hw _)

theorem push (i : Fin n) : (μ n).map (m.pull i) =
    (μ n).withDensity (fun x => ENNReal.ofReal (m.density i x)) := by
  have := isFiniteMeasure_withDensity_ofReal (int (m.cd i)).2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (m.cpull i).aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (m.cd i).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), m.change i f.continuous]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (m.density_nn _ _),smul_eq_mul,density,mul_assoc]

theorem cost (i : Fin n) {G : Space n → ℝ} (hg : Continuous G) :
    let H := fun y => K * G y / w (y i)
    Integrable (fun x => H (m.pull i x)) (μ n) ∧
      (∫ x, H (m.pull i x) ∂μ n) = m.c * K * ∫ y, G y ∂μ n := by
  intro H
  have hm : Measurable H := (measurable_const.mul hg.measurable).div
    (m.cw.measurable.comp (measurable_pi_apply _))
  have he : (fun x => (ENNReal.ofReal (m.density i x)).toReal • H x) =ᵐ[μ n]
      (fun x => m.c * K * G x) := by
    filter_upwards [ae_grid ∅] with x hx
    rw [ENNReal.toReal_ofReal (m.density_nn _ _), smul_eq_mul]
    have hp := m.hp _ (hx i).1
    unfold H density
    field_simp
  have hf := (m.cd i).measurable.ennreal_ofReal
  constructor
  · change Integrable (H ∘ m.pull i) (μ n)
    rw [← integrable_map_measure hm.aestronglyMeasurable (m.cpull i).aemeasurable, m.push,
      integrable_withDensity_iff_integrable_smul' hf
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact ((int hg).const_mul _).congr he.symm
  · rw [← integral_map (m.cpull i).aemeasurable hm.aestronglyMeasurable, m.push,
      integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _ =>
        ENNReal.ofReal_lt_top), integral_congr_ae he, integral_const_mul]

def rate (t : ℝ) := (m.c * w (m.T t))⁻¹ * (1-t^2) / (1-m.T t^2)

theorem rate_le {t : ℝ} (ht : |t| < 1) : |m.rate t| ≤ K := by
  have hp := mul_pos m.hc (m.hp _ (m.inner ht))
  have ht' := m.inner ht
  have hb := m.bound _ ht'
  rw [m.inv (abs_le.mp ht.le)] at hb
  have hu : 0 < 1-m.T t^2 := by nlinarith [(abs_lt.mp ht').1,(abs_lt.mp ht').2]
  have hv : 0 < 1-t^2 := by nlinarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  rw [rate, abs_of_pos (by positivity : 0 < (m.c * w (m.T t))⁻¹ * (1-t^2) / (1-m.T t^2)),
    div_le_iff₀ hu, inv_mul_le_iff₀ hp]
  linarith

theorem part {F : Space n → ℝ} {x : Space n} {i j : Fin n} {d : ℝ}
    (ht : |x i| < 1) (hd : Part F (m.pull i x) j d) :
    Part (fun z => F (m.pull i z)) x j (d * if j = i then m.rate (x i) else 1) := by
  by_cases hji : j = i
  · subst j
    let u := fun t => (m.T (x i + t * W x i) - m.T (x i)) / (1 - m.T (x i)^2)
    have hu : HasDerivAt u (m.rate (x i)) 0 := by
      have ha : HasDerivAt m.T (m.c * w (m.T (x i)))⁻¹ (x i + 0 * W x i) := by
        simpa using m.dT ht
      simpa only [Function.comp_def, one_mul, rate, W] using!
        (((ha.comp 0 (((hasDerivAt_id' (0:ℝ)).mul_const (W x i)).const_add (x i))).sub_const
          (m.T (x i))).div_const (1 - m.T (x i)^2))
    have he (t : ℝ) : m.pull i (line x i t) = line (m.pull i x) i (u t) := by
      ext k
      by_cases hki : k = i
      · subst k
        simp only [pull, Function.update_self,line,ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,
          Pi.single_eq_same,mul_one,W,u]
        have hi := abs_lt.mp (m.inner ht)
        have hp : 0 < 1 - m.T (x i)^2 := by nlinarith [hi.1,hi.2]
        rw [div_mul_cancel₀ _ hp.ne']; ring
      · simp [pull,line,ray,e,hki]
    have hv : HasDerivAt (fun t => F (line (m.pull i x) i t)) d (u 0) := by
      rw [show u 0 = 0 by simp [u]]; exact hd
    unfold Part
    simpa only [he,Function.comp_def,eq_self,ite_true] using! hv.comp 0 hu
  · have he (t : ℝ) : m.pull i (line x j t) = line (m.pull i x) j t := by
      ext k
      by_cases hki : k = i
      · subst k; simp [pull,line,ray,e,Ne.symm hji]
      · simp [pull,line,ray,e,hki,W,hji]
    unfold Part
    simp only [he,ite_eq_right hji,mul_one]
    exact hd

theorem pull_cuts (i : Fin n) {x : Space n}
    (hx : ∀ j, |x j| < 1 ∧ x j ∉ cuts ∪ cuts.image m.S) : Regular (m.pull i x) := by
  apply regular_of_grid
  intro j
  by_cases hji : j = i
  · subst j
    rw [pull, Function.update_self]
    refine ⟨m.inner (hx i).1, fun ht => (hx i).2 (Finset.mem_union_right _ ?_)⟩
    exact Finset.mem_image.mpr ⟨m.T (x i),ht,m.inv (abs_le.mp (hx i).1.le)⟩
  · rw [pull,Function.update_of_ne hji]
    exact ⟨(hx j).1,fun ht => (hx j).2 (Finset.mem_union_left _ ht)⟩

include m in
theorem transfer (h : GridCheeger n) (i : Fin n) : Cheeger (fun x => w (x i)) (5*K) := by
  intro F G hf hg hm hd
  let H := fun y : Space n => K * G y / w (y i)
  obtain ⟨hi,he⟩ := m.cost i hg
  have hm' : Center (fun _ => 1) (fun x => F (m.pull i x)) := by
    intro b
    simp only [one_mul]
    rw [m.change i (F := fun x => |F x|) hf.abs, m.change i (F := fun x => |F x - b|)
      (by fun_prop)]
    exact mul_le_mul_of_nonneg_left (hm b) m.hc.le
  have hh := h (cuts ∪ cuts.image m.S) (fun x => F (m.pull i x)) (fun x => H (m.pull i x))
    (hf.comp (m.cpull i)) hi hm' (by
      intro x hx
      obtain ⟨d,h₁,h₂⟩ := hd _ (m.pull_cuts i hx)
      have hk := m.hk
      refine ⟨_, fun j => m.part (hx i).1 (h₁ j), ?_⟩
      have hp : 0 < w (m.pull i x i) := by rw [pull,Function.update_self]; exact m.hp _ (m.inner (hx i).1)
      have hlen : len (fun j => d j * if j = i then m.rate (x i) else 1) ≤ K * len d := by
        conv => rhs; rw [← abs_of_nonneg (by linarith : 0 ≤ K), ← len_mul]
        apply len_mono
        intro j
        rw [abs_mul,abs_mul,mul_comm,abs_of_nonneg (by linarith : 0 ≤ K)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        split
        · exact m.rate_le (hx i).1
        · simpa using hk
      refine hlen.trans ?_
      unfold H
      rw [le_div_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ K)])
  unfold H at hh
  rw [m.change i (F := fun x => |F x|) hf.abs,he] at hh
  apply le_of_mul_le_mul_left _ m.hc
  linarith
end MarginalMap

end Face
end CubeLocal
