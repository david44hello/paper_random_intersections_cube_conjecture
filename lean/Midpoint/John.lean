-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Contacts
public import Midpoint.External.PaperLib.Geometry.Convex.MinkowskiNorm
public import Midpoint.External.TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

@[expose] public section
noncomputable section
open MeasureTheory Set Filter CubeLocal Matrix Convex Module
open scoped Topology RealInnerProductSpace
namespace Midpoint

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {K : Set (Space n)}

theorem contact_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Eucl n ≃L[ℝ] F) (ht : T.IsMaxVolumeEllipsoid) :
    ∃ v : Fin n → Eucl n, (∀ i, ‖v i‖ = 1 ∧ ‖T (v i)‖ = 1) ∧
      Submodule.span ℝ (range v) = ⊤ := by
  obtain ⟨m,w,c,hw,_,_,he⟩ := ht.exists_sum_rankOne_eq_id
  have hs : Submodule.span ℝ (range w) = ⊤ := by
    apply top_unique
    intro x _
    have hx := congrArg (fun f : Eucl n →L[ℝ] Eucl n => f x) he
    rw [_root_.sum_apply, ContinuousLinearMap.id_apply] at hx
    rw [← hx]
    apply Submodule.sum_mem
    intro i _
    rw [_root_.smul_apply, InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i)))
  have h := Submodule.exists_fun_fin_finrank_span_eq ℝ (range w)
  rw [hs, finrank_top, finrank_euclideanSpace_fin] at h
  obtain ⟨v,hv,hv',-⟩ := h
  refine ⟨v,fun i => ?_,hv'⟩
  obtain ⟨j,hj⟩ := hv i
  rw [← hj]
  exact hw j

theorem contact_equiv (v : Fin n → Eucl n) (h : Submodule.span ℝ (range v) = ⊤) :
    ∃ A : Eucl n ≃ₗ[ℝ] Space n, ∀ x i, A x i = ⟪v i,x⟫ := by
  let f : Eucl n →ₗ[ℝ] Space n := LinearMap.pi (fun i => (innerSL ℝ (v i)).toLinearMap)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hker : Submodule.span ℝ (range v) ≤ LinearMap.ker (innerSL ℝ x).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change ⟪x,v i⟫ = 0
      rw [real_inner_comm]
      exact congrFun hx i
    rw [h] at hker
    have hx' : ⟪x,x⟫ = 0 := hker (Submodule.mem_top (x := x))
    exact inner_self_eq_zero.mp hx'
  exact ⟨f.linearEquivOfInjective inj (by simp [Eucl,Space]), fun _ _ => rfl⟩

/-- A linear image of the closed Euclidean ball inside K, and n independent
contact functionals defining outer coordinate strips in the ball coordinates. -/
theorem john_position (hk : Body K) :
    ∃ (A R : Eucl n ≃ₗ[ℝ] Space n) (v : Fin n → Eucl n),
      (∀ x, ‖x‖ ≤ 1 → A x ∈ K) ∧ (∀ x, A x ∈ K → R x ∈ cube n) ∧
      (∀ i, ‖v i‖ = 1) ∧ (∀ x i, R x i = ⟪v i,x⟫) := by
  have h : IsCenteredSymmetricConvexBody K :=
    ⟨hk.convex,hk.compact.isClosed,hk.compact.isBounded,zero_interior hk,hk.symm⟩
  let F := MinkowskiNormedSpace K h
  have heq : finrank ℝ (Eucl n) = finrank ℝ (MinkowskiNormedSpace K h) := by
    rw [MinkowskiNormedSpace.finrank_eq]
    simp [Eucl,Space]
  obtain ⟨T, ht⟩ := TauCeti.exists_isMaxVolumeEllipsoid heq
  obtain ⟨v,hv,hs⟩ := contact_basis T ht
  obtain ⟨R,hR⟩ := contact_equiv v hs
  let A := T.toLinearEquiv.trans (MinkowskiNormedSpace.linearEquiv K h)
  have ha (x : Eucl n) : A x ∈ K ↔ ‖T x‖ ≤ 1 := by
    rw [← mem_closedBall_zero_iff]
    exact MinkowskiNormedSpace.mem_closedBall_zero_one_iff.symm
  refine ⟨A,R,v,fun x hx => (ha x).mpr ?_,?_,fun i => (hv i).1,hR⟩
  · simpa using ((T : Eucl n →L[ℝ] F).le_of_opNorm_le ht.norm_le_one x).trans
      (by simpa using hx : (1:ℝ) * ‖x‖ ≤ 1)
  · intro x hx
    apply cube_mem.mpr
    intro i
    rw [hR]
    have hh := ht.norm_innerSL_comp_symm_le_one (hv i).1 (hv i).2
    have hb := ((innerSL ℝ (v i)).comp (T.symm : F →L[ℝ] Eucl n)).le_of_opNorm_le hh (T x)
    simpa [Real.norm_eq_abs] using hb.trans (by simpa using (ha x).mp hx : 1 * ‖T x‖ ≤ 1)

end Midpoint
