-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Approx
public import Midpoint.Support.CubeLocal.Proofs.Face.Combine

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

abbrev Sample (n : ℕ) := Space n × ℝ × Space n

def sample (f : Space n → ℝ) (x : Space n) : Sample n := (x, f x, weighted x (grad f x))
def coeff (f : Space n → ℝ) := (∫ x, f x ∂μ n, β f)

namespace Approx
variable {f : Space n → ℝ} {δ : ℝ} (u : Approx f δ)

theorem compact_range :
    ∃ s : Set (Sample n), IsCompact s ∧ ∀ k, ∀ x ∈ cube n, sample (u.F k) x ∈ s := by
  obtain ⟨M,hM⟩ := u.bdd
  obtain ⟨r,hr⟩ := u.lim.isCompact_insert_range.bddAbove
  let T : Set (Space n) := Icc (fun _ => -(2*r)) (fun _ => 2*r)
  refine ⟨cube n ×ˢ Icc (-M) M ×ˢ T, (cube_body n).compact.prod
    (isCompact_Icc.prod isCompact_Icc), fun k x hx => ⟨hx, abs_le.mp (hM k x hx), ?_⟩⟩
  have hb (i : Fin n) : |weighted x (grad (u.F k) x) i| ≤ 2*r := by
    have hw (j) := (bounds hx j).2.1
    rw [weighted, abs_mul, abs_of_nonneg (hw i)]
    have hl := (u.smooth k).slopes (u.osc k) hx
    refine (Finset.single_le_sum (f := fun j => W x j * |grad (u.F k) x j|)
      (fun j _ => mul_nonneg (hw j) (abs_nonneg _)) (Finset.mem_univ i)).trans (hl.trans ?_)
    exact mul_le_mul_of_nonneg_left (hr (mem_insert_of_mem _ (mem_range_self k))) (by norm_num)
  exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

theorem tendsto_sample :
    ∀ᵐ x ∂μ n, Tendsto (fun k => sample (u.F k) x) atTop (𝓝 (sample f x)) := by
  filter_upwards [u.conv] with x hx
  exact tendsto_const_nhds.prodMk_nhds (hx.1.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => (hx.2 i).const_mul (W x i)))

/-- Dominated convergence for any continuous observable of the weighted
gradient, value, position and a converging finite-dimensional parameter. -/
theorem test {E : Type} [TopologicalSpace E] {c : ℕ → E} {b : E}
    (hc : Tendsto c atTop (𝓝 b)) (G : E → Sample n → ℝ) (hg : Continuous G.uncurry) :
    Tendsto (fun k => ∫ x, G (c k) (sample (u.F k) x) ∂μ n) atTop
      (𝓝 (∫ x, G b (sample f x) ∂μ n)) := by
  obtain ⟨s,hs,hs'⟩ := u.compact_range
  obtain ⟨M,hM⟩ := (hc.isCompact_insert_range.prod hs).bddAbove_image hg.norm.continuousOn
  apply tendsto_integral_of_dominated_convergence (fun _ => M)
  · intro k
    have hF := (u.smooth k).cont
    have hd := (u.smooth k).cgrad
    have hh : Continuous (sample (u.F k)) := by unfold sample weighted; fun_prop
    exact (hg.comp (continuous_const.prodMk hh)).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards [ae_cube n] with x hx
    exact hM (mem_image_of_mem _ (show (c k, sample (u.F k) x) ∈ insert b (range c) ×ˢ s from
      ⟨mem_insert_of_mem _ (mem_range_self k),hs' k x hx⟩))
  · filter_upwards [u.tendsto_sample] with x hx
    exact (hg.tendsto _).comp (hc.prodMk_nhds hx)

theorem plain (G : Sample n → ℝ) (hg : Continuous G) :
    Tendsto (fun k => ∫ x, G (sample (u.F k) x) ∂μ n) atTop
      (𝓝 (∫ x, G (sample f x) ∂μ n)) :=
  u.test (tendsto_const_nhds (x := (0:ℝ))) (fun _ => G) (hg.comp continuous_snd)

theorem lim_L : Tendsto (fun k => L (u.F k)) atTop (𝓝 (L f)) :=
  u.plain (fun s => D s.1 * s.2.1) (by unfold D sqNorm; fun_prop)

theorem lim_coeff : Tendsto (fun k => coeff (u.F k)) atTop (𝓝 (coeff f)) := by
  refine (u.plain (fun s => s.2.1) (by fun_prop)).prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  have hh := (u.plain (fun s => W s.1 i * s.2.2 i) (by fun_prop)).const_mul (15/8)
  simpa only [sample, weighted, ← mul_assoc, ← sq, β] using hh

def remV (c : ℝ × Space n) (s : Sample n) (i : Fin n) := s.2.2 i - W s.1 i * c.2 i
def remF (c : ℝ × Space n) (s : Sample n) := s.2.1 - c.1 - ∑ i, c.2 i * s.1 i

theorem remV_eq (g : Space n → ℝ) (x : Space n) :
    remV (coeff g) (sample g x) = residual g x := by
  ext i; simp [remV, coeff, sample, residual, weighted, mul_sub]

theorem estimates (he : ∀ k, Estimates (u.F k) (u.radius k)) : Estimates f δ := by
  have hv := u.test u.lim_coeff (fun c s => sqNorm (remV c s))
    (by unfold Function.uncurry sqNorm remV; fun_prop)
  have hn := u.test u.lim_coeff (fun c s => len (remV c s))
    (by unfold Function.uncurry remV; fun_prop)
  simp_rw [remV_eq] at hv hn
  have hs := u.test u.lim_coeff (fun c s => remF c s ^ 2)
    (by unfold Function.uncurry remF; fun_prop)
  have ha := u.test u.lim_coeff (fun c s => |remF c s|)
    (by unfold Function.uncurry remF; fun_prop)
  exact ⟨ge_of_tendsto' u.lim_L (fun k => (he k).nonneg),
    le_of_tendsto_of_tendsto' hv ((u.lim.const_mul 380).mul u.lim_L) fun k => (he k).grad_sq,
    le_of_tendsto_of_tendsto' hs ((u.lim.const_mul 1520).mul u.lim_L) fun k => (he k).value_sq,
    le_of_tendsto_of_tendsto' (hn.add ha) (u.lim_L.const_mul 12375000) fun k => (he k).first⟩

end Approx

end Face
end CubeLocal
