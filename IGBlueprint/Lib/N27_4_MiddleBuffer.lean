import IGBlueprint.Lib.N27_4_InnerBuffer
import IGBlueprint.Lib.N4_1Seg

/-! Room around the image of a cap in the middle cap (Node 27.4, card 169). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem middle_room {N : Nest} (hN : N.valid) {X : Launch} (hX : X.valid N)
    {A : Cap} (ha : A.within N.middle) :
    IsCompact (capBody X A) ∧
      ∀ p ∈ capBody X A, ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ⊆ middleRoom X N := by
  have hmo := hN.2.2.2.2
  obtain ⟨c1, c2, c3⟩ := cap_buffer hX hN.2.1 ha hmo.2.2.1
  refine ⟨c1, fun p hp => ?_⟩
  have hp1 : p ∈ X.embed '' closure (onSphere N.middle.inside) :=
    image_mono (closure_mono ha.2.2.1) hp
  have hp2 : p ∉ capRim X N.middle := Set.disjoint_left.1 c2 hp
  obtain ⟨U, hU, hpU, hUs⟩ := N4_1.hloc_cap hX hN.2.1 hmo.2.2.1
    (fun x hx => ⟨hmo.1.trans_le hx.1, hx.2.trans_lt hmo.2.1⟩) p hp1 hp2
  refine ⟨U ∩ (capRim X N.middle)ᶜ, hU.inter c3.isOpen_compl, ⟨hpU, hp2⟩, fun q hq => ?_⟩
  by_cases h : q ∈ closure half
  · exact Or.inr ⟨hUs ⟨hq.1, h⟩, hq.2⟩
  · exact Or.inl h

end IGBlueprint.Lib.N27_4
