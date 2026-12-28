-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.LongMean

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

open scoped Topology

/-- Constants used only in the quantitative section estimate. -/
structure GainConstants (a δ ε κ η : ℝ) : Prop where
  sizes : MixSizes δ ε κ
  cutoff : a ∈ Ioc (0:ℝ) (1/4)
  log : D a ≤ δ^2/4 / 100000
  eps : ε ≤ δ^2/4 / 100000
  large : 1000 ≤ bandFactor δ
  eta : 0 < η
  tiny : η ≤ 1/1000
  small : bandFactor δ * η ≤ δ^2/4 / 1000000

theorem choose_gain_constants : ∃ a δ ε κ η : ℝ, GainConstants a δ ε κ η := by
  let δ : ℝ := 1/(4*Real.exp 8000)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/4 := by
    have h := Real.add_one_le_exp 8000
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have he : bandFactor δ = 1000 := by
    have h : 1/(4*δ) = Real.exp 8000 := by unfold δ; field_simp
    rw [bandFactor,h,Real.log_exp]
    norm_num
  let ε := δ^2/4/100000
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1/10 := by unfold ε; nlinarith [pow_le_pow_left₀ hd.le hd' 2]
  let κ := ε*δ/100
  have ht : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [D_zero] using (D_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  obtain ⟨a,⟨ha,ha'⟩,ha''⟩ := ((eventually_mem_nhdsWithin.and
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1/4 from
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).and
      (ht.eventually (ge_mem_nhds hε))).exists
  refine ⟨a,δ,ε,κ,ε/10000,⟨hd,hd',hε,hε',by unfold κ; positivity,le_rfl⟩,
    ⟨ha,ha'.le⟩,ha'',le_rfl,he.ge,by positivity,by linarith,?_⟩
  rw [he]
  unfold ε
  exact le_of_eq (by ring)

theorem near_absorb {k N F L M p u T γ η : ℝ}
    (hk : 1000 ≤ k) (hn : 0 ≤ N) (hf : 0 ≤ F) (hp : 0 ≤ p) (hu : 0 ≤ u)
    (hs : p ≤ η) (hs' : u ≤ η) (ht : T ≤ 264*F)
    (hm : M^2 ≤ (p+u)*(N+T))
    (hL : L ≤ 2/5*N + 3/5*M^2)
    (hη : η ≤ 1/1000) (hγ : k*η ≤ γ/1000000) :
    100*N - γ/16*F ≤ k*(2*N + 2*M^2 - 102*N*u) - k*(22/5)*L := by
  have h₁ : M^2 ≤ 2*η*(N+264*F) :=
    hm.trans ((mul_le_mul_of_nonneg_left (by linarith : N+T ≤ N+264*F) (add_nonneg hp hu)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have h₂ : N/10 - 400*η*F ≤ (2*N+2*M^2-102*N*u) - 22/5*L := by
    linarith only [h₁,hL,mul_le_mul_of_nonneg_left hs' hn,mul_le_mul_of_nonneg_left hη hn,
      mul_nonneg (hp.trans hs) hf,hn]
  have hk₀ : 0 ≤ k := by linarith
  have h₃ : 400*k*η ≤ γ/16 := by linarith [mul_nonneg hk₀ (hp.trans hs)]
  linarith only [mul_le_mul_of_nonneg_left h₂ hk₀,mul_le_mul_of_nonneg_right hk hn,
    mul_le_mul_of_nonneg_right h₃ hf]

theorem far_absorb {d P γ F ε T : ℝ} (hd : 3/4 ≤ d) (hg : 0 ≤ γ) (hf : 0 ≤ F)
    (he : 0 ≤ ε) (he' : ε ≤ γ/100000) (ht : T ≤ 264*F) :
    2*d*P + γ*F ≤ 2*d*(P+γ*F) - 6*ε*T := by
  linarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg hg hf),
    mul_le_mul_of_nonneg_left ht he,mul_le_mul_of_nonneg_right he' hf,mul_nonneg hg hf]

theorem joint_absorb {d P γ F N D V J : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hf : 0 ≤ F) (hn : 0 ≤ N) (hD : 0 ≤ D) (hD' : D ≤ γ/100000)
    (hV : d*V ≤ N+264*F) (hJ : d*J ≤ 32*N+P+512*D*F) :
    d^2*(γ/10000*V + 2*J) ≤ (100*N - γ/16*F) + (2*d*P + γ*F) := by
  have h₁ := mul_le_mul_of_nonneg_left hV (mul_nonneg hd hg)
  have h₂ := mul_le_mul_of_nonneg_left hJ hd
  have h₃ : d*γ*N ≤ N := by
    exact mul_le_of_le_one_left hn ((mul_le_of_le_one_right hd hg').trans hd')
  have h₄ : d*γ*F ≤ γ*F := by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hd'
  have h₅ : d*D*F ≤ γ/100000*F :=
    mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left hD hd').trans hD') hf
  linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_of_le_one_left hn hd',mul_nonneg hg hf,hn]

end Midpoint
