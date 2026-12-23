import IGBlueprint.S68OrderData
import IGBlueprint.Lib.N68_1Fin
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.Lib.N68_2Fin
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N65_4FinIFin
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.Lib.N68_3Fin
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S51Tour
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs
import IGBlueprint.Joining
import IGBlueprint.S64Disk
import IGBlueprint.S65Original
import IGBlueprint.LowStops
import IGBlueprint.Lib.N68_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 68.1. The cut in the child's intrinsic coordinates is
carried back before following the original boundary chord. -/
theorem n68_1 (K : ℝ) (w : Word) (u : ℂ) (e : Sph)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H)
    (he : e ∈ frontier half) :
    ∀ᵐ g ∂w.field K, ∀ C D₀,
      let d : TargetFrame := ⟨K,w,e,g⟩
      (fusedAt K w g u).witness e → d.surrounds C u → d.reduces u C D₀ →
        WitnessStops d u C D₀ := by
  exact (Lib.N68_1Fin.n68_1_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 n25_6 (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) K w u e hK hw hu he

/-- 68.2. The jump is to the earlier side in the signed
lower-followed-by-reversed-upper index. -/
theorem n68_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, regularFlanks K w u g := by
  exact (Lib.N68_2Fin.n68_2_of (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) (Lib.N66_3Fin.bankMatch_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7) (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) n67_1 n35_3) K w u hK hw hu

/-- 68.3. The normalized half-plane statement includes the
transport to all bounded Jordan charts in jordanFilling. -/
theorem n68_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.stoppedProfile K) :
    stoppedFilling K w (treeFill K w) ∧
    (∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K,
      ((treeFill K w g).rev.map exchange) =
        treeFill K (w.complement K) (exchangeSigned K g) := by
  exact (Lib.N68_3Fin.n68_3_of n35_3 (fun K w a b => (n51_3 K w a b).1) n64_5 n64_7 (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) (Lib.N66_3Fin.bankMatch_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7) (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) n67_1 n25_6) K w hK hw

/-- 68.4. Test the winding on the boundary of the product
of disjoint parameter intervals in a physical Jordan chart. The filling
is taken with its order: `stoppedFilling` (68.3) below eight, `highOrder` (44.1) from eight on. -/
theorem n68_4 (K : ℝ) (w : Word) (G : HGraph) (hK : 4 < K) (hw : w.stoppedProfile K)
    (hl : K < 8 → stoppedFilling K w G) (hh : 8 ≤ K → highOrder K w G) :
    ∀ U a b f, Bornology.IsBounded (points U) → StripChart f (onSphere U) a b →
      ∀ᵐ g ∂w.field K, noRectangleCrossing ((G g).map f) ∧ noCrossingIntervals (G g) f := by
  exact (Lib.N68_4Fin.n68_4_of n34_2 n34_3 n34_4 n35_3 (fun K w a b => (n51_3 K w a b).1) n64_5 n64_7 (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩)) (Lib.N66_3Fin.bankMatch_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7) (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3) n67_1 n25_6) K w G hK hw hl hh

end IGBlueprint
