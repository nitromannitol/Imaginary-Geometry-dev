import IGBlueprint.LowStopsData
import IGBlueprint.Lib.N63_5Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N65_4FinIFin
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.Lib.N67_1Fin
import IGBlueprint.Lib.N65_4FinPAsm
import IGBlueprint.Lib.N67_2Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S36Jordan
import IGBlueprint.S47Radial
import IGBlueprint.S48Block
import IGBlueprint.S48Closing
import IGBlueprint.S48Concat
import IGBlueprint.S49Fill
import IGBlueprint.S50Proper
import IGBlueprint.S57Rooted
import IGBlueprint.S63Host
import IGBlueprint.S63Graphs
import IGBlueprint.Joining
import IGBlueprint.S64Disk
import IGBlueprint.S65Original

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 67.1. The candidate carries the child and continuing intervals
and the original lift separately from its projected landing. -/
theorem n67_1 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    (w.complement K).stoppedProfile K ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K, stoppingLaw K w u g ∧ stopsExchange K w u g := by
  exact (Lib.N67_1Fin.n67_1_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 n25_6 (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) (Lib.N65_4Fin.lapRule'_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7))) K w u hK hw hu

/-- 63.5. The physical occurrence in the unweighted host is
compared to the actual plane arm before changing ends. -/
theorem n63_5 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (hK : narrow K) (hB : PlaneList.law (dual K) P B) :
    (∀ u ∈ H, ∀ᵐ g ∂Word.bare.field K, stoppingLaw K .bare u g ∧
      stopsExchange K .bare u g) ∧
    ∀ᵐ x ∂P, ∀ i j,
      let d := Host.mk K (B x) i j
      d.clean → ∀ s : Side,
        let A := (stoppedArm K .bare d.q d.g s).map d.inC
        A.Prefix (d.actualArm s) ∧ A.finish = d.attachment s ∧
          A.Prefix (d.b.arm d.j s) ∧
          (matchingAccess K .bare d.q d.g s).vertex = exchange (d.common (d.foot s)) ∧
          ∀ h : ℕ, pt (d.b.label h) ∈ d.D → h ≠ j →
            let v := value (InverseOn d.inC half (pt (d.b.label h)))
            let g := exchangeSigned K d.g
            (stoppedPrecedes K .bare d.g v d.q ↔
              stoppedPrecedes K (criticalPair K) g (localCoord exchange d.q) (localCoord exchange v)) := by
  exact (Lib.N63_5Fin.n63_5_of ⟨n34_2,n34_3,n34_4,n35_3,n36_2,n48_1,n48_3,n48_4⟩ n50_2 n63_1 (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) n67_1) P K B hK hB

/-- 67.2. The complete arms continue along their own ordered
shore intervals. The index uses the open-area curve in 49.4. -/
theorem n67_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.filling K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K,
      let A := insertedFill K w g
      let X := targetBranch K w (pt u) g
      let t := A.firstTime {pt u}
      (∀ s,
        let B := (stoppedBank K w u g s).after (stoppedArm K w u g s)
        B.start = (stoppedArm K w u g s).finish ∧
        B.finish = pt 0 ∧ B.trace ⊆ closure s.opp.physicalRay ∧
        ∀ y ∈ X.trace ∩ s.opp.physicalRay, y ∈ B.trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ z ∈ H,
        let Y := stoppedLoop K w u g E
        pt z ∉ Y.trace → ∀ v ∈ A.times (pt z),
          Y.winds z (if v < t then 1 else 0) := by
  exact (Lib.N67_2Fin.n67_2_of n35_3 (fun K w a b => (n49_4 K w a b).1) n64_5 n64_7 (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) n67_1) K w u hK hw hu

end IGBlueprint
