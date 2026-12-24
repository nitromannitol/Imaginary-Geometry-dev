import IGBlueprint.S71SummaryData
import Mathlib.MeasureTheory.Measure.Stieltjes
import IGBlueprint.HydroCuts
import IGBlueprint.Lib.N71_4Fin
import IGBlueprint.Lib.N71_5Fin
import IGBlueprint.Lib.N71_6Fin
import IGBlueprint.Lib.N71_7Fin
import IGBlueprint.S43Matching
import IGBlueprint.Lib.N71_3Fin
import IGBlueprint.Lib.N66_3FinUsdShp
import IGBlueprint.Lib.N50_2FinOne
import IGBlueprint.Lib.N65_1FinTop
import IGBlueprint.Lib.N65_4FinIFin
import IGBlueprint.Lib.N65_4FinSts
import IGBlueprint.Lib.N65_4FinMe4
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S35Targets
import IGBlueprint.S47Radial
import IGBlueprint.S57Rooted
import IGBlueprint.S63Graphs
import IGBlueprint.S65Original
import IGBlueprint.Lib.N71_1Fin
import IGBlueprint.S42First
import IGBlueprint.S44Order
import IGBlueprint.S47High
import IGBlueprint.S53Dual
import IGBlueprint.S66Proper
import IGBlueprint.S68Order
import IGBlueprint.Lib.N71_2FinAsm

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Combining the proper, whole-plane and area-clock forms.
The projection at each target has its own probability-one event. -/
theorem n71_1 (K : ℝ) (hK : 4 < K) :
    (∀ (w : Word) (u : ℂ) (D : HitBook), w.branching K → u ∈ H →
      D.forProfile w u →
      (K < 8 → lowerProper K w u ∧ lowProgramRange D K w u) ∧
      (8 ≤ K → upperProper D K w u)) ∧
    (∀ p : Seed, p.sector K → conicalConclusion K p) ∧
    ∀ (w : Word) (U : Window) (f : SphereMap) (a b : Sph),
      w.stoppedProfile K → Bornology.IsBounded (points U) →
      StripChart f (onSphere U) a b →
      physicalFilling K w (correctedFill K w) f U ∧ actualAreaReverse K w U f ∧
      (∀ᵐ g ∂w.field K,
        noRectangleCrossing ((correctedFill K w g).map f) ∧ noCrossingIntervals (correctedFill K w g) f) ∧
      (K < 8 → stoppedFilling K w (treeFill K w) ∧
        ∀ G, stoppedFilling K w G → G =ᵐ[w.field K] treeFill K w) ∧
      (8 ≤ K → highProjections K w U f ∧ highConclusion K w U f ∧
        (w.filling K → highFill K w =ᵐ[w.field K] graphPath K w)) := by
  exact (Lib.N71_1Fin.n71_1_of n42_2 n44_2 n47_4 n53_5 n66_3 n68_3 n68_4) K hK

/-- The singular measure is tested on every compact preterminal
time interval so an infinite terminal capacity is allowed. -/
theorem n71_2 (K : ℝ) (w : Word) (U : Window) (f : SphereMap) (a b : Sph)
    (hK : 4 < K) (hw : w.stoppedProfile K) (hb : Bornology.IsBounded (points U))
    (hf : StripChart f (onSphere U) a b) :
    ∀ u ∈ closure half, u ≠ pt 0 → ∀ᵐ g ∂w.field K,
      let A := correctedFill K w g
      let T := sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u}
      let C := fun t => projectionValue (areaPrefix U f A t) u
      (∀ t ∈ Ioo 0 T, ∃ F : StieltjesFunction ℝ, EqOn F C (Icc 0 t) ∧
        (F.measure.restrict (Ioo 0 t)).MutuallySingular volume) ∧
      (K = 8 → w = .bare → u = pole → StrictMonoOn C (Ioo 0 T)) := by
  exact (Lib.N71_2Fin.n71_2_of _ (fun K hK w U f a b h1 h2 h3 => ((n71_1 K hK).2.2 w U f a b h1 h2 h3).2.2.2.imp (fun h e => (h e).1) id) n35_3) K w U f a b hK hw hb hf

/-- The opposite band at six has genuinely open unoccupied
disks and the uncentered zero ray enters them near the target. -/
theorem n71_3 (u : ℂ) (hu : u ∈ H) :
    (let w := Word.adjacent (-3/π) (3/π)
     w.branching 6 ∧ (3 : ℝ) ∈ rationalAngles) ∧
    ∀ᵐ g ∂(Word.bare.field 6),
      let Z := geometricBanks 6 .bare u g
      let Y := oppositeBank Z
      let X := radialPath 6 .bare u g
      let A := (Ray.geometry hWin u
        (halfRay (dual 6) 0 (Word.bare.unsigned 6) u (-g)) 0)
      ∀ ε > 0, ∃ C ∈ Y.disks,
        let V := coverIn u '' C.U
        V ⊆ pt '' Metric.ball u ε ∧ V.Nonempty ∧
        InjOn (coverIn u) C.U ∧ Disjoint C.U Z.occupied ∧
        IsComp (half \ (coverIn u '' Z.rim)) V ∧
        Disjoint V ((X.map (diskToHalf u)).trace) ∧ (V ∩ A.trace).Nonempty := by
  exact (Lib.N71_3Fin.n71_3_of (Lib.N66_3Fin.used66_3_of n35_3 n47_2 (Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3) n63_7 (Lib.N65_4Fin.stemStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_4Fin.rideStep ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩ (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3)) (Lib.N65_4Fin.measStep_of ⟨n35_3,n47_2,(Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3),n63_7⟩))) u hu

/-- These are the two literal angles of the counterexample,
represented by their real lifts in the complementary sector. -/
theorem n71_4 :
    let p := doublePeriodSeed
    ∀ᵐ x ∂wpField p.r,
      let d := sectorWalls p x.rep
      let b := wallLines p d
      let L := sheets p (π/2) d.1 1
      let V := b.2.gapRegion L
      ∀ θ ∈ ({7*π/2,4*π} : Set ℝ), ∀ s : ℝ, ∃ z ∈ V,
        z.re < s ∧ z ∈ range (sheets p θ (originRay p θ x.rep).sequence 0).pos := by
  exact Lib.N71_4Fin.n71_4

/-- Neither of the stopped colors can pairwise merge on a
prescribed dense list, even with the sign of the order fixed. -/
theorem n71_5 (z : SeedList) (hz : inHalf z) :
    let w := Word.bare
    let P := w.field 8
    (∀ u ∈ H, ∀ᵐ g ∂P, betweenArms 8 w u g) ∧
    ∀ s : Side,
      let A := fun g i => let p := matchingPair 8 w (z i) g
                          (s.select p.1 p.2).path
      (∀ᵐ g ∂P, ∃ i j, i ≠ j ∧ Disjoint (A g i).trace (A g j).trace) ∧
      ∃ i j, i ≠ j ∧ 0 < P {g | Disjoint (A g i).trace (A g j).trace} := by
  exact (Lib.N71_5Fin.n71_5_of_inputs n43_3 n43_4) z hz

theorem n71_6 :
    backwards (chordal 12 (.adjacent 0 2)) = inChart exchange (chordal 12 (.adjacent 0 2)) ∧
    chordal 12 (.adjacent 0 2) ≠ chordal 12 (.adjacent 2 0) := by
  exact Lib.N71_6Fin.n71_6

theorem n71_7 :
    let w := Word.adjacent 3 3
    chordal 8 withZeroJumps = chordal 8 w ∧
    ∀ᵐ g ∂w.field 8, ¬∃ A : Curve, A.start = pt 0 ∧ A.finish = pole ∧
      A.times pole = {1} ∧ A.trace = closure half ∧
      A.projectsTo half pole (graphPath 8 w g) := by
  exact Lib.N71_7Fin.n71_7

end IGBlueprint
