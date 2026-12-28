-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Face.Deriv

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal
namespace Face

variable {n : ℕ}

/-- A flux vanishing at both endpoints. Its derivative is bounded above
by 4γ minus a continuous majorant of the outer strip indicator. -/
def flux (t : ℝ) := t * (1-t^2) / denom t

@[fun_prop] theorem cflux : Continuous flux :=
  Continuous.div (by fun_prop) (by unfold denom; fun_prop) (fun t => (denom_pos t).ne')

theorem dflux {t : ℝ} (ht : 0 < 1-t^2) :
    HasDerivAt flux ((1-t^2)/denom t - strip t) t := by
  have hw := ((hasDerivAt_id' t).pow 2).const_sub 1
  have hd := ((hasDerivAt_id' t).mul hw).div ((hw.const_mul 250).const_add 1)
    (by simp only [Pi.pow_apply]; positivity)
  have hh : HasDerivAt (fun u => u * (1-u^2)/(1+250*(1-u^2))) ((1-t^2)/denom t - strip t) t := by
    convert! hd using 1
    simp only [denom, strip, max_eq_left ht.le, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually (lt_mem_nhds ht)] with u hu
  exact congrArg (fun z => u * (1-u^2)/(1+250*z)) (max_eq_left (le_of_lt hu))

theorem Part.at_slice {F : Space n → ℝ} {x : Space n} {i : Fin n} {t d : ℝ}
    (hd : Part F (ray x (e i) t) i d) (hw : 0 < W (ray x (e i) t) i) :
    HasDerivAt (fun u => F (ray x (e i) u)) (d / W (ray x (e i) t) i) t := by
  let w := W (ray x (e i) t) i
  have he (u : ℝ) : line (ray x (e i) t) i ((u-t)/w) = ray x (e i) u := by
    change x + t • e i + ((u-t)/w) • (w • e i) = x + u • e i
    rw [smul_smul, div_mul_cancel₀ _ (show w ≠ 0 from hw.ne'), add_assoc, ← add_smul,
      add_sub_cancel]
  have hh : HasDerivAt (fun u => F (line (ray x (e i) t) i u)) d ((t-t)/w) := by
    rw [sub_self,zero_div]; exact hd
  simpa only [Function.comp_def, he, mul_one_div] using!
    hh.comp t (((hasDerivAt_id' t).sub_const t).div_const w)

namespace Clip
variable (k : Clip n)

theorem flux_bound {x : Space n} (hx : x ∈ cube n) (i : Fin n) (hw : 0 < W x i) :
    (W x i / denom (x i) - strip (x i)) * k.A x i +
      flux (x i) * (k.dA x i / W x i) ≤
    4 * γ * k.A x i + k.B x i - strip (x i) * k.A x i := by
  have hd := denom_pos (x i)
  have h1 : W x i / denom (x i) ≤ 4 * γ := by
    rw [div_le_iff₀ hd, denom, max_eq_left (show 0 ≤ 1 - x i ^ 2 from hw.le)]
    unfold W γ
    linarith
  have h2 : flux (x i) * (k.dA x i / W x i) ≤ k.B x i := by
    rw [show flux (x i) * (k.dA x i / W x i) = x i * k.dA x i / denom (x i) by
      change x i * W x i / denom (x i) * _ = _; field_simp,
      div_le_iff₀ hd]
    exact (k.outward hx i).trans (le_mul_of_one_le_right (k.B_nn _ i) (denom_ge _))
  linarith [mul_le_mul_of_nonneg_right h1 (k.A_nn x i)]

theorem outer_coord (i : Fin n) :
    (∫ x, strip (x i) * k.A x i ∂μ n) ≤
      4 * γ * (∫ x, k.A x i ∂μ n) + ∫ x, k.B x i ∂μ n := by
  let F := fun x => 4 * γ * k.A x i + k.B x i - strip (x i) * k.A x i
  have hf : Continuous F := by unfold F; fun_prop
  suffices h : 0 ≤ ∫ x, F x ∂μ n by
    unfold F at h
    rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
      integral_add (int (by fun_prop)) (int (by fun_prop)), integral_const_mul] at h
    exact sub_nonneg.mp h
  apply slice i hf
  intro x hx hi
  let y := ray x (e i)
  have hy : Continuous y := by unfold y ray; fun_prop
  let P := fun t => flux t * k.A (y t) i
  have hp : Continuous P := cflux.mul ((k.cA i).comp hy)
  have hz : P 1 - P (-1) = 0 := by norm_num [P,flux]
  rw [← hz]
  apply sub_le_int hp (hf.comp hy) {Real.sqrt (1-γ), -Real.sqrt (1-γ)} (by norm_num)
  intro t ht hs
  have hti : y t i = t := ray_i hi t
  have hyc : y t ∈ cube n := ray_mem hx hi (Ioo_subset_Icc_self ht)
  have hw : 0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
  have hw' : 0 < W (y t) i := by rwa [W, hti]
  have hn : W (y t) i ≠ γ := by
    rw [W,hti]
    intro he
    have hsq : t^2 = Real.sqrt (1-γ)^2 := by
      rw [Real.sq_sqrt (by norm_num [γ])]; linarith
    exact hs (by simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq))
  refine ⟨_, (dflux hw).mul ((k.A_deriv (y t) i hn).at_slice hw'), ?_⟩
  have hb := k.flux_bound hyc i hw'
  unfold F
  simp only [Function.comp_apply, W, y, ray_i hi] at hb ⊢
  exact hb

theorem faceouter :
    (∫ x, k.tail x ∂μ n) ≤ 4 * γ * (∫ x, ∑ i, k.A x i ∂μ n) + 3000 * ∫ x, trH k.f x ∂μ n := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => k.outer_coord i
  rw [sum_int (fun i x => strip (x i) * k.A x i) (by intro; fun_prop), Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_int (fun i x => k.A x i) k.cA, sum_int (fun i x => k.B x i) k.cB] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [← integral_const_mul]
  have ht := k.smooth.ctr
  exact mono (by fun_prop) (by fun_prop) fun _ hx => k.sum_B hx
end Clip

end Face
end CubeLocal
