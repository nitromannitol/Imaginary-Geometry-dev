import IGBlueprint.Lib.N69_1FinOpb

/-!
# Node 69.1: step `OpenStep`

`openStep_of`: the step `OpenStep` from 66.3 (the shape of the banks) and 35.3 (the radial path starts like the chord).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Open35_3)

/-- **`OpenStep`.** -/
theorem openStep_of (h66 : Open66_3) (h35 : Open35_3) : OpenStep := by
  intro K w u hK hw hu
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨⟨-, -, l3⟩, -, -⟩ := h66 K w u hK hw hu
  have hvh : pt u ∈ half := ⟨u, hu, rfl⟩
  obtain ⟨g1, -, -, g4⟩ := h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have h1 := N57_1Fin.of_graph hK0 hw.1.1 g1 (early_ae hK hw.1)
  have h2 := N57_1Fin.of_graph hK0 hw.1.1 g1 (p := fun c => c.run 0 = pt 0) (by
    exact (N15_1.ae_start_ready hK0 (N5_2.ready_of_legal hw.1)).mono fun c h => h)
  have h4 := g4 pole N17_2Chart.pole_mem (pt u) (subset_closure hvh) (OnePoint.coe_ne_infty u)
  have hv0 : pt u ≠ pt 0 := fun h => N57_1Fin.ne_zero_of_H hu (OnePoint.coe_injective h)
  filter_upwards [l3, h1, h2, h4] with g ⟨sh, _⟩ a1 a2 a4
  intro Z hfree t ht
  have e1 : N36_2Fin.targetBranch K w pole g = graphPath K w g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  have e2 : N36_2Fin.targetBranch K w (pt u) g = (IGBlueprint.radialPath K w u g).map (diskToHalf u) := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right hv0, ite_eq_right (show pt u ≠ pole from OnePoint.coe_ne_infty u), ite_eq_left hvh]; rfl
  rw [N1_1.map_id, N1_1.map_id, e1, e2, ← sh.1.2.2.2.2.2] at a4
  have henc := sh.2.2.2.2.1
  have hO : Opn u Z (fullLift K w u g) (graphPath K w g) :=
    ⟨hu, henc, by change _ ⊆ (IGBlueprint.geometricBanks K w u g).closed; rw [henc.2.1]; exact fun _ hz h => connectedComponentIn_subset _ _ h hz, sh.1.2.1, sh.2.1, sh.2.2.1, sh.1.2.2.1, sh.1.2.2.2.2.1, hfree, a2, a4, a1⟩
  exact hO.contacts ht

end IGBlueprint.Lib.N69_1Fin
