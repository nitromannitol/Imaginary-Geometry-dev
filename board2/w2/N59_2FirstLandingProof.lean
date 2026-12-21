import IGBlueprint.S59Deck
import IGBlueprint.Lib.N59_2CrosscutActual
import IGBlueprint.Lib.N1_1Join

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

theorem first_landing_direction_of_start {A : Curve} (hA : A.start=pt 0) :
    firstLandingDirection A := by
  intro C hc hC x h1
  obtain ⟨t,ht,he⟩ := hc
  have h0 : C.start=realPt 0 := by
    rw [←he,N1_1J.part_start] at hA
    exact hA
  obtain ⟨hdir,hcont⟩ := crosscut_direction_actual hC h0 h1
  exact ⟨hdir,hcont⟩

end IGBlueprint.Lib.N59_2

#print axioms IGBlueprint.Lib.N59_2.first_landing_direction_of_start
