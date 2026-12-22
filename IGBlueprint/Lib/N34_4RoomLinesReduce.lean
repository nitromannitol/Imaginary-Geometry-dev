import IGBlueprint.Lib.N34_4RoomConvex
import IGBlueprint.Lib.N34_3_WideRemaining
import IGBlueprint.S32Contour
import IGBlueprint.S32Walls

/-! # Node 34.4: room convexity from the flow lines of one mark

At a fixed point `w` the parts of the plane visited before and after `w` meet only on the two flow
lines from `w` (node 32.3). So the contour between two visits of a room is in no other room as soon
as the two flow lines from each fixed point of another room miss that room. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is visited both before and after `w` lies on the two branches from `w`. -/
theorem past_future_subset {c : Contour} (hc : c.atArea) {w : ℂ} {A B : Curve}
    (hcb : c.commonBoundary w A B) :
    c.η '' Iic (c.through w) ∩ c.η '' Ici (c.through w) ⊆ {y | pt y ∈ A.trace ∪ B.trace} := by
  rintro y ⟨⟨s, hs, hsy⟩, ⟨t, ht, hty⟩⟩
  have hL : pt y ∈ (c.side w .left).trace := by
    rw [N34_3.side_trace hc.1 w .left, ← hsy]
    exact mem_sideRun_left c w hs
  have hR : pt y ∈ (c.side w .right).trace := by
    rw [N34_3.side_trace hc.1 w .right, ← hty]
    exact N34_3.mem_sideRun_right c w ht
  have h : pt y ∈ (c.side w .left).trace ∩ (c.side w .right).trace := ⟨hL, hR⟩
  rw [hcb.2.2] at h
  exact h.resolve_left (OnePoint.coe_ne_infty y)

/-- **Room convexity** from the two flow lines of each fixed mark of another room. -/
theorem room_convex_of_lines (h28_3 : type_of% @IGBlueprint.n28_3)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 0 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hg : ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
      IsComp (points ((ordinaryContour k (h x)).openSide z e)) (points (l.window z)))
    (hlines : ∀ (w : ℂ) (Lw Rw : Ω → Ray),
      ordinarySample P (.plane (period k)) k w (π/2) h Lw →
      ordinarySample P (.plane (period k)) k w (-π/2) h Rw →
      ∀ᵐ x ∂P, ∀ (e : Side) (l : Lens), l.atWalls k (wallData L R x) e →
        w ∈ points ((ordinaryContour k (h x)).openSide z e) → w ∉ points (l.window z) →
        Disjoint (onSphere (l.window z))
          ((planeBranch w (Lw x)).trace ∪ (planeBranch w (Rw x)).trace)) :
    ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
      ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
      ∀ t ∈ Icc s u,
        ((ordinaryContour k (h x)).outward z e).run t
          ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
        ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z) := by
  refine room_convex_of_point h32_2 k P z h L R hk hu hl hg fun w => ?_
  obtain ⟨Lw, hLw⟩ := N34_3.exists_sample h28_3 k P z h L (π/2) hk hu hl w (π/2)
  obtain ⟨Rw, hRw⟩ := N34_3.exists_sample h28_3 k P z h L (π/2) hk hu hl w (-π/2)
  have hcb := (h32_3 k P w h Lw Rw ⟨hk, hu⟩ hp hLw hRw).1
  filter_upwards [ae_atArea k ⟨hk, hu⟩ P z h L (π/2) h32_2 hl, hcb, hlines w Lw Rw hLw hRw]
    with x ha hb hx e l hle hw hwl
  refine disjoint_left.2 fun y hy hy' => ?_
  exact disjoint_left.1 (hx e l hle hw hwl) ⟨y, hy, rfl⟩ (past_future_subset ha hb hy')

end IGBlueprint.Lib.N34_4
