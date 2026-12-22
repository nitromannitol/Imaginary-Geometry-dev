import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_ReadSlots
import IGBlueprint.Lib.N8_1_BankLabels
import IGBlueprint.Lib.N8_1_BankOrdered

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem ReadCuts {s : Side} {u : Wall} {C : Curve} (hg : ArcGood8 s u C)
    {m : ℕ} {L : Fin (m+1) → ℝ} {Z : Fin m → Sph} (hc : Cuts8 s u C L Z) :
    ∃ b : Fin m → ℝ, StrictMono b ∧ (∀ j, 0 < b j) ∧
      (∀ j, inc8 s C (realPt (s.sign * b j)) = Z j) ∧ rem8 s u C = coWall8 b L := by
  obtain ⟨P, rfl, rfl, hp, rfl⟩ := hg
  have hfree : Free8 P.side P.arc := ⟨hp.2.2.1, hp.2.1, hp.2.2.2.1⟩
  obtain ⟨hbank, θ, hbij, hcont, h0, hrun⟩ := BankClock hfree
  have hmono := BankOrdered hbij hcont h0
  obtain ⟨-, a, ha, haI, haZ, hlab⟩ := hc
  have hex : ∀ j, ∃ r, r ∈ Ioi (0 : ℝ) ∧ θ r = a j := fun j => hbij.surjOn (haI j)
  choose b hb hθb using hex
  have hbm : StrictMono b := by
    intro i j hij
    refine (hmono.lt_iff_lt (hb i) (hb j)).1 ?_
    rw [hθb, hθb]; exact ha hij
  refine ⟨b, hbm, hb, fun j => ?_, ?_⟩
  · rw [← hrun (b j) (hb j), hθb, haZ]
  · rw [(RemRead P.side P.data).2 P rfl rfl hp]
    refine ReadSlots hp hbm hb fun r hr i hi => ?_
    rw [BankLabels hp hbank hbij hcont hrun r hr]
    refine hlab (θ r) (hbij.mapsTo hr) i ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [← hθb j]; exact hmono (hb j) hr (hi.1 j hj)
    · rw [← hθb j]; exact hmono hr (hb j) (hi.2 j hj)

end IGBlueprint.Lib.N8_1StageAlign
