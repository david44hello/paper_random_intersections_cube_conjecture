-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.DirectFace.Tensor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}
namespace Direct

variable {s : Finset ℝ} {F G : Space n → ℝ}

/-- A continuous test with its weighted coordinate derivatives controlled
by an arbitrary integrable majorant, in the exact grid test class. -/
theorem variance_unit (hc : Continuous F) (hi : Integrable G (μ n))
    (hb : ∀ x ∈ cube n, F x ∈ Icc (0:ℝ) 1)
    (hd : ∀ x, Free s x → ∃ v : Space n, (∀ i, Part F x i (v i)) ∧ len v ≤ G x) :
    (∫ x, F x ^ 2 ∂μ n) - (∫ x, F x ∂μ n)^2 ≤ c * ∫ x, G x ∂μ n := by
  have hh (x : Space n) (hx : Free s x) : (∀ i, Part F x i (d F x i)) ∧ len (d F x) ≤ G x := by
    obtain ⟨v,hv,hl⟩ := hd x hx
    have he : d F x = v := funext fun i => (show HasDerivAt _ _ _ from hv i).deriv
    rw [he];exact ⟨hv,hl⟩
  have hle : ∀ᵐ x ∂μ n, len (d F x) ≤ G x := (free_ae s).mono fun x hx => (hh x hx).2
  have hd' : Integrable (fun x => len (d F x)) (μ n) := by
    refine hi.mono' (mlen hc).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (len_nn _)]
  have hJ := bobkov n s F hc hb (fun x hx => (hh x hx).1) hd'
  have hu := integral_mono_ae (μ := μ n) (f := J F)
    (g := fun x => profile (F x) + c * G x) (int_J hc hb hd')
    ((int (F := fun x => profile (F x)) (by unfold profile; fun_prop)).add (hi.const_mul _))
    (by
      filter_upwards [hle,ae_cube n] with x hx hm
      have hv := combine_le (profile_nn (hb x hm)) (len (d F x))
      rw [abs_of_nonneg (len_nn _)] at hv
      exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num [c]))))
  have hv := hJ.trans hu
  rw [integral_add (int (by unfold profile; fun_prop)) (hi.const_mul _),integral_const_mul] at hv
  simp only [profile,mul_sub,mul_one,← sq] at hv
  rw [integral_sub (int hc) (int (by fun_prop))] at hv
  linarith

theorem variance_bounded (hc : Continuous F) (hi : Integrable G (μ n))
    {b : ℝ} (hp : 0 < b) (hb : ∀ x ∈ cube n, 0 ≤ F x ∧ F x ≤ b)
    (hd : ∀ x, Free s x → ∃ v : Space n, (∀ i, Part F x i (v i)) ∧ len v ≤ G x) :
    (∫ x, F x ^ 2 ∂μ n) - (∫ x, F x ∂μ n)^2 ≤ c * b * ∫ x, G x ∂μ n := by
  have hh := variance_unit (s := s) (F := fun x => F x/b) (G := fun x => G x/b)
    (hc.div_const _) (hi.div_const _) (fun x hx =>
      ⟨div_nonneg (hb x hx).1 hp.le,(div_le_iff₀ hp).mpr (by simpa using (hb x hx).2)⟩)
    (fun x hx => by
      obtain ⟨v,hv,hle⟩ := hd x hx
      refine ⟨fun j => b⁻¹ * v j,fun j => ?_,?_⟩
      · have ht := hv j
        unfold Part at *
        simpa only [div_eq_inv_mul] using! ht.div_const b
      · rw [len_mul, abs_of_pos (inv_pos.mpr hp),div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp.le))
  simp_rw [div_pow,integral_div,div_pow] at hh
  field_simp at hh
  linarith

theorem median_sq (hc : Continuous F) (hm : Center (fun _ => 1) F) :
    (∫ x, F x ^ 2 ∂μ n) ≤
      2 * ((∫ x, F x ^ 2 ∂μ n) - (∫ x, F x ∂μ n)^2) := by
  let m := ∫ x, F x ∂μ n
  have h1 := hm m
  simp only [one_mul] at h1
  have h2 : |m| ≤ ∫ x, |F x - m| ∂μ n := abs_integral_le_integral_abs.trans h1
  have h3 := mono (F := fun x => 2 * |m| * |F x - m|) (G := fun x => (F x - m)^2 + m^2)
    (by fun_prop) (by fun_prop) (fun x _ => by
      nlinarith [sq_nonneg (|F x - m| - |m|), sq_abs (F x - m),sq_abs m])
  rw [integral_const_mul,integral_add (int (by fun_prop)) (integrable_const _),
    integral_const,probReal_univ,one_smul] at h3
  have h4 : (∫ x, (F x - m)^2 ∂μ n) = (∫ x, F x ^ 2 ∂μ n) - m^2 := by
    simp_rw [sub_sq]
    rw [integral_add (int (by fun_prop)) (integrable_const _),
      integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_mul_const, integral_const_mul,
      integral_const,probReal_univ,one_smul]
    unfold m; ring
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg m)
  rw [← sq, sq_abs] at h5
  change _ ≤ 2 * (_ - m^2)
  linarith

theorem truncation (hc : Continuous F) (hi : Integrable G (μ n))
    {b : ℝ} (hp : 0 < b) (hb : ∀ x ∈ cube n, 0 ≤ F x ∧ F x ≤ b)
    (hd : ∀ x, Free s x → ∃ v : Space n, (∀ i, Part F x i (v i)) ∧ len v ≤ G x)
    (hm : Center (fun _ => 1) F) :
    (∫ x, F x ^ 2 ∂μ n) ≤ 23/5 * b * ∫ x, G x ∂μ n := by
  have h := variance_bounded hc hi hp hb hd
  unfold c at h
  linarith [median_sq hc hm]

end Direct
end Face
end CubeLocal
