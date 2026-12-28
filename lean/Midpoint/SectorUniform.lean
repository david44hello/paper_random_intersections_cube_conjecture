-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.SectorModel
public import Midpoint.CutCharges

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal
namespace Midpoint

variable {n m k b d : ℕ} {F : Cuts n m}

def SectorBounds (d : ℕ) (C ε c : ℝ) :=
  ∀ B : Set (Space d), Body B → B ⊆ cube d → contacts B → loss B < ε →
    ∀ i, (c*(Face.μ d).real (sector B i) + C*sectorDepth B i ≤
      ∫ x in sector B i, score x ∂Face.μ d) ∧
    c*sparseRate ((Face.μ d).real (sector B i)) + C*sectorDepth B i ≤
      ∫ x in sector B i, totalWeight x ∂Face.μ d

theorem SectorBounds.weaken {C ε c ε' c' : ℝ} (h : SectorBounds d C ε c)
    (he : ε' ≤ ε) (hc : c' ≤ c) : SectorBounds d C ε' c' := by
  intro B hB hq hax hp i
  obtain ⟨ha,hb⟩ := h B hB hq hax (hp.trans_le he) i
  exact ⟨(add_le_add_left (mul_le_mul_of_nonneg_right hc measureReal_nonneg) _).trans ha,
    (add_le_add_left (mul_le_mul_of_nonneg_right hc
      (rate_nn measureReal_nonneg measureReal_le_one)) _).trans hb⟩

theorem sectors_uniform (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ d ≤ N, SectorBounds d C ε c := by
  induction N with
  | zero =>
    refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro d hd
    obtain rfl : d = 0 := by omega
    exact fun _ _ _ _ _ i => Fin.elim0 i
  | succ m ih =>
    obtain ⟨ε,c,hε,hc,h⟩ := ih
    obtain ⟨a,p,ha,hp,hu⟩ := sector_score m C hC
    obtain ⟨b,q,hb,hq,hv⟩ := sector_weight m C hC
    have ht : SectorBounds (m+1) C (min a b) (min p q) := by
      intro B hB hB' hax hL i
      obtain ⟨ha',hb'⟩ := lt_min_iff.mp hL
      exact ⟨(add_le_add_left (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg)
          _).trans (hu B hB hB' hax ha' i),
        (add_le_add_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (rate_nn measureReal_nonneg measureReal_le_one)) _).trans (hv B hB hB' hax hb' i)⟩
    refine ⟨min ε (min a b),min c (min p q),lt_min hε (lt_min ha hb),
      lt_min hc (lt_min hp hq),?_⟩
    intro d hd
    rcases (Nat.le_succ_iff.mp hd) with hd|rfl
    · exact (h d hd).weaken (min_le_left _ _) (min_le_left _ _)
    exact ht.weaken (min_le_right _ _) (min_le_right _ _)

theorem Cuts.sparse.peak_bounds (h : F.sparse k b) {C ε c t : ℝ} (ht : 0 ≤ t)
    (hsmall : (b:ℝ)*t < ε) (hp : ∀ e, F.fraction e ≤ t)
    (hs : ∀ d ≤ cutK k b, SectorBounds d C ε c) (i : Fin n) :
    (c*F.peakMass i + C*F.peakDepth i ≤
      h.events.localSum momentTerm (.inl i) - 2*h.events.prob (.inl i)) ∧
    c*sparseRate (F.peakMass i) + C*F.peakDepth i ≤ h.events.localSum W (.inl i) := by
  obtain ⟨d,hd,⟨M⟩⟩ := h.local_model i
  have hl : loss M.B < ε := by
    rw [M.loss_eq]
    exact lt_of_le_of_lt ((F.active_bound i).trans ((sum_card_bound hp _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h.link_le i) ht))) hsmall
  rw [M.direct h,M.local h weight_continuous,M.depth_eq,M.mass_eq]
  exact hs d hd M.B M.body M.inside M.axis hl M.j

end Midpoint
