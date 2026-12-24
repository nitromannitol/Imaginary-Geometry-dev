import IGBlueprint.Lib.N34_4Assembly
import IGBlueprint.Lib.N34_4BandOrder
import IGBlueprint.Lib.N34_4RoomConvexOf
import IGBlueprint.Lib.N34_4TwoSeed
import IGBlueprint.Lib.N34_4EveryMeeting
import IGBlueprint.Lib.N34_4BandLiftProof
import IGBlueprint.Lib.N34_4Reading

/-!
# 34.4: the assembly

`n34_4_of` is the statement of node 34.4 from the statements of the nodes below it and the pieces of the reading that
are still open (`Pieces`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

theorem roomsStep_of
(h28_3 : type_of% @IGBlueprint.n28_3) (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_1 : type_of% @IGBlueprint.n32_1) (h31_6 : type_of% @IGBlueprint.n31_6)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (h28_4 : type_of% @IGBlueprint.n28_4) : RoomsStep := by
  intro Ω _ k P z h L R hk hu hp hl hr
  exact bandRooms k P z h L R (@h28_3) (@h29_5) (@h29_7) (@h29_8) (@h32_1) (@h31_6) (@h32_2) (@h32_3) (@h28_4)
    hk hu hp hl hr (cofinalBanks (@h28_3) (@h29_5) (@h29_7) (@h29_8) k P z h L R hk hu hp hl hr)

/-- The order side, from `band_lift` alone. -/
theorem bandOrderStep_closed (h27_5 : N28_4Fin.Frozen27_5) (h28_2 : N28_4Fin.Frozen28_2)
    (h28_3 : type_of% @IGBlueprint.n28_3) (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (hbl : ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ)
      (h : Ω → PlaneField) (L R : Ω → Ray), 2 < k → k < 4 → IsProbabilityMeasure P →
      ordinarySample P (.plane (period k)) k z (π/2) h L →
      ordinarySample P (.plane (period k)) k z (-π/2) h R →
      ∀ᵐ x ∂P, ∀ e : Side, ∃ f : ℝ → ℂ, Continuous f ∧
        (∀ t, Complex.exp (f t) + z = (ordinaryContour k (h x)).η
          ((ordinaryContour k (h x)).through z + e.sign * Real.exp t)) ∧
        ∀ t, f t ∈ closure ((incidentPair k (wallData L R x) e).1.gapRegion
          (incidentPair k (wallData L R x) e).2)) :
    BandOrderStep :=
  bandOrderStep_of (@h32_2) (@h32_3)
    (room_convex (@h28_3) (@h32_2) (@h32_3) (@every_meeting)
      (fun k θ φ hk hu _ _ => two_seed_rule h27_5 h28_2 ⟨lt_trans (by norm_num) hk, hu⟩ θ φ))
    (@hbl)

theorem n34_4_of (H : Pieces)
    (h29_5 : type_of% @IGBlueprint.n29_5)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (h32_1 : type_of% @IGBlueprint.n32_1) (h31_6 : type_of% @IGBlueprint.n31_6)
    (h32_2 : type_of% @IGBlueprint.n32_2) (h32_3 : type_of% @IGBlueprint.n32_3)
    (h28_4 : type_of% @IGBlueprint.n28_4)
    {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ ∀ e, (c x).onDisks k (d x) z e) ∧
    cellLaw P k z d (wallSection k L h) c :=
  n34_4 (bandOrderStep_closed H.h27_5 H.h28_2 (@H.h28_3) (@h32_2) (@h32_3)
      (fun k P z h L R hk hu hp hl hr => band_lift k P z h L R hk hu hp hl hr))
    (bandReadingStep_of H (roomsStep_of (@H.h28_3) (@h29_5) (@h29_7) (@h29_8) (@h32_1) (@h31_6) (@h32_2) (@h32_3) (@h28_4)))
    (@H.h28_3) (@h29_5) (@h29_7) (@h29_8) (@h32_1) (@h31_6) (@h32_2) (@h32_3) (@h28_4) k P z h L R hk hu hp hl hr

end IGBlueprint.Lib.N34_4
