-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Midpoint.Support.CubeLocal.Proofs.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CubeLocal

variable {n : ℕ}

theorem Body.frame {K : Set (Space n)} (hK : Body K) (A : Frame n) :
    Body (A '' K) := by
  refine ⟨hK.compact.image A.continuous_of_finiteDimensional, hK.convex.linear_image A.toLinearMap,
    ?_, ?_⟩
  · have ho : IsOpen (A '' interior K) :=
      A.toContinuousLinearEquiv.isOpenMap _ isOpen_interior
    exact (hK.interiorNonempty.image A).mono
      (interior_maximal (image_mono interior_subset) ho)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hK.symm _ hx, map_neg A x⟩

theorem frame_cube (A : Frame n) : Body (A '' cube n) := (cube_body _).frame A

end CubeLocal
