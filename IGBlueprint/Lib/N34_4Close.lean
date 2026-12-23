import IGBlueprint.Lib.N34_4Final
import IGBlueprint.Lib.N34_4ArmExit
import IGBlueprint.Lib.N34_4PairOrder
import IGBlueprint.S27Common
import IGBlueprint.S28Returns
import IGBlueprint.S28Graph
import IGBlueprint.S29Banks
import IGBlueprint.S29Cones
import IGBlueprint.S31Winding
import IGBlueprint.S32Order
import IGBlueprint.S32Contour
import IGBlueprint.S32Walls

/-!
# 34.4: the node closed

`pieces` fills `Pieces` (`arm_exit_room`, `ae_pairOrder`, `ae_pairDir`, the nodes 27.5, 28.2, 28.3), and `n34_4_closed`
is the statement of node 34.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

theorem pieces : Pieces where
  h27_5 := @IGBlueprint.n27_5
  h28_2 := @IGBlueprint.n28_2
  h28_3 := @IGBlueprint.n28_3
  armExit := fun B hF w => by
    filter_upwards [arm_exit_room B.two B.four B.left B.right B.rooms hF w (null_mark B w)] with x h
    obtain ⟨own, r₀, h⟩ := h
    refine ⟨own, r₀, fun u hu huW => ?_⟩
    obtain ⟨s, ha, β, b, hc, ht, hb, he, hr, hn, hx, hs⟩ := h u hu huW
    exact ⟨s, ha, β, b, ⟨hc, ht, hb, he, fun r h => ⟨(hr r h).1, (hr r h).2, hn r h⟩⟩, hx, hs⟩
  pairOrder := fun hk _ hF z => ae_pairOrder hk hF z
  pairDir := fun hk _ hF z => ae_pairDir hk hF z

/-- Node 34.4. -/
theorem n34_4_closed {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    (∀ᵐ x ∂P, (c x).atMark z ∧ ∀ e, (c x).onDisks k (d x) z e) ∧
    cellLaw P k z d (wallSection k L h) c :=
  n34_4_of pieces (@IGBlueprint.n29_5) (@IGBlueprint.n29_7) (@IGBlueprint.n29_8) (@IGBlueprint.n32_1)
    (@IGBlueprint.n31_6) (@IGBlueprint.n32_2) (@IGBlueprint.n32_3) (@IGBlueprint.n28_4) k P z h L R hk hu hp hl hr

end IGBlueprint.Lib.N34_4
