import IGBlueprint.S48ReverseData
import IGBlueprint.Lib.N48_5Fin
import IGBlueprint.Lib.N56_9Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N65_4FinIFin
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S51Tour
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs
import IGBlueprint.S65Original
import IGBlueprint.LowStops
import IGBlueprint.S68Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.5. Reversal in the real, signed field gauge.
The reciprocal field and target maps are in jordanFilling. -/
theorem n48_5 (K : ℝ) (hK : narrow K) :
    realCritical K ∧ stoppedFilling K (criticalPair K) (pairedFill K) ∧
    stoppedFilling K .bare (plainFill K) ∧
    (∀ᵐ g ∂Word.bare.field K,
      ((plainFill K g).rev.map exchange) = pairedFill K (reverseSigned K g)) ∧
    (∀ᵐ g ∂(criticalPair K).field K,
      ((pairedFill K g).rev.map exchange) = plainFill K (reverseSigned K g)) := by
  exact (Lib.N48_5Fin.n48_5_of n34_2 n34_3 n34_4 n35_3 (fun K w a b => (n51_3 K w a b).1) n68_3) K hK

/-- 56.9. The target is prescribed. The interior code does
not retain a choice of later boundary continuation. -/
theorem n56_9 (K : ℝ) (w : Word) (z : SeedList)
    (hK : narrow K) (hw : w.stoppedProfile K) (hz : inHalf z) :
    Recovers (w.field K) (interiorCode K w z) (treeFill K w) ∧
    Recovers (w.field K) (stoppedCode K w z) (treeFill K w) ∧
    ∀ v ∈ closure half, Recovers (w.field K) (interiorCode K w z) (tourTargets K w v) := by
  exact (Lib.N56_9Fin.n56_9_of n51_3 (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) n67_1) K w z hK hw hz

end IGBlueprint
