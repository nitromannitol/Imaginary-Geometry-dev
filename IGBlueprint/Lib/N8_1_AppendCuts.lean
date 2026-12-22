import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_JoinChange
import IGBlueprint.Lib.N8_1_SnocSlots

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem AppendCuts {s : Side} {u : Wall} {A B : Curve} {x : ℝ}
    {m : ℕ} {L : Fin (m+1) → ℝ} {Z : Fin m → Sph}
    (ha : Cuts8 s u A L Z) (hb : Piece8 s u A B x) :
    Cuts8 s u (A.join B) (Fin.snoc L x) (Fin.snoc Z A.finish) := by
  obtain ⟨hAs, b, hbm, hbi, hbZ, hbL⟩ := ha
  obtain ⟨hJS, θ, hθ, hθrun, f, hf, hfrun, hback, hright⟩ := JoinChange hAs hb
  have hS := SnocSlots hbm hbi hf (fun t ht => (hfrun t ht).1) hθ
  refine ⟨hJS, Fin.snoc (f ∘ b) θ, hS.1, hS.2.1, ?_, ?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last]; exact hθrun
    | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ((hfrun _ (hbi j)).2).trans (hbZ j)
  · intro t ht i hslot
    induction i using Fin.lastCases with
    | last =>
        rw [Fin.snoc_last]
        exact hright t ⟨hS.2.2.2 t hslot, ht.2⟩
    | cast i =>
        obtain ⟨hlt, hpull⟩ := hS.2.2.1 i t hslot
        obtain ⟨t', ht', hft, heq⟩ := hback t ⟨ht.1, hlt⟩
        rw [heq, Fin.snoc_castSucc]
        exact hbL t' ht' i (hpull t' ht' hft)

end IGBlueprint.Lib.N8_1StageAlign
