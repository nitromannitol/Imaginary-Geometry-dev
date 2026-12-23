import IGBlueprint.Lib.N34_4Assembly
import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N34_4BandLift
import IGBlueprint.Lib.N34_4RoomEnds
import IGBlueprint.Lib.N34_4BandDense
import IGBlueprint.Lib.N14_1RecordLimit

/-! Node 34.4: `bandOrder` from the two pieces still to come, written out as hypotheses:
`room_convex` (`tasks/34.4/RoomConvexRoot.lean`) and `band_lift` (`BlockRoot.lean`).
The lift of the block (`block_lift` of `BandOrderRoot.lean`) is derived on the way. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

/-- `BandOrderStep` from `room_convex` and `band_lift`. -/
theorem bandOrderStep_of
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (hrc : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
      (h : Ω → PlaneField) (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      (∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e) →
      ∀ᵐ x ∂P, ∀ e : Side, ∀ l : Lens, l.atWalls k (wallData L R x) e →
        ∀ s ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
        ∀ u ∈ l.hits z ((ordinaryContour k (h x)).outward z e),
        ∀ t ∈ Icc s u,
          ((ordinaryContour k (h x)).outward z e).run t
            ∈ onSphere ((ordinaryContour k (h x)).openSide z e) →
          ((ordinaryContour k (h x)).outward z e).run t ∈ onSphere (l.window z))
    (hbl : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
      (h : Ω → PlaneField) (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      ∀ᵐ x ∂P, ∀ e : Side, ∃ f : ℝ → ℂ, Continuous f ∧
        (∀ t, Complex.exp (f t) + z = (ordinaryContour k (h x)).η
          ((ordinaryContour k (h x)).through z + e.sign * Real.exp t)) ∧
        ∀ t, f t ∈ closure ((incidentPair k (wallData L R x) e).1.gapRegion
          (incidentPair k (wallData L R x) e).2)) :
    BandOrderStep := by
  intro Ω _ k P z h L R hk hu hp hl hr hg
  filter_upwards [hg, hbl k P z h L R hk hu hp hl hr, room_ends k P z h L R hk hu hp hl hr hg,
    hrc k P z h L R hk hu hp hl hr hg, open_times_dense k P z h L R h32_2 h32_3 hk hu hp hl hr,
    ae_atArea k ⟨by linarith, hu⟩ P z h L (π/2) h32_2 hl] with x hR hF hE hC hD ha
  intro e l hwall
  obtain ⟨hinj, -, hrooms⟩ := hR e
  obtain ⟨hcpt, hch, hcomp⟩ := hrooms l hwall
  have hDG : points l.dom ⊆ (incidentPair k (wallData L R x) e).1.gapRegion
      (incidentPair k (wallData L R x) e).2 := by
    obtain ⟨y, hy, hD'⟩ := hwall.1.2.1
    rw [hD']
    exact connectedComponentIn_subset _ _
  have htrace : pt '' points ((ordinaryContour k (h x)).openSide z e)
      ⊆ ((ordinaryContour k (h x)).outward z e).trace := by
    have h1 : pt '' points ((ordinaryContour k (h x)).openSide z e)
        ⊆ ((ordinaryContour k (h x)).side z e).trace :=
      image_subset_iff.2 interior_subset
    refine h1.trans (Eq.subset ?_)
    unfold Contour.outward Side.select
    split_ifs
    · exact (N14_1.trace_rev_eq _).symm
    · rfl
  obtain ⟨f, hfc, hfe, hfm⟩ := hF e
  obtain ⟨F, hFc, hFa, hFG, ha0, ha1⟩ := run_lift ha z e f hfc hfe _ hfm
  obtain ⟨c0, c1, he0, he1, hends⟩ := hE e l hwall
  refine ordered_of_pieces (V := points ((ordinaryContour k (h x)).openSide z e))
    hwall.1.1 hDG hinj.injOn hcpt hch hcomp htrace (hD e) (hC e l hwall) ?_
  exact lift_of_band (V := points ((ordinaryContour k (h x)).openSide z e))
    hDG hinj.injOn hinj.image_eq hcpt hcomp htrace (hD e) (hC e l hwall) F hFc hFa hFG ha0 ha1
    hends he0 he1

end IGBlueprint.Lib.N34_4

end
