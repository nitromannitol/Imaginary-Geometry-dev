import IGBlueprint.LowStopsData
import IGBlueprint.Lib.N63_1FinStp

/-!
# Node 63.5: the statement, and the steps

The functions of a stop are those of `N56_9FinDefs`, the functions of a host those of `N63_1FinDefs`; `stoppedLoop`, `exteriorClose`,
`stoppedPrecedes` are repeated here over them.

The steps. As in nodes 50.2 and 63.1, `Every Φ` says that almost surely `Φ` holds for each clean host of a list of plane rays.
* `JntStep`: the stops of 67.1 exist and are exchanged at the random target of each clean host.
* `HitStep`: the first stop is the attachment (from 63.1).
* `OrdStep`: a label in the common disk is before the target, for the arms and for their images.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (stoppedLoop exteriorClose stoppedPrecedes)
export IGBlueprint.Lib.N56_9Fin (stoppedBank stopCandidates matchingAccess stoppedArm stoppingLaw stopsExchange properShape geometricBanks fullLift Open67_1 Used66_3)
export IGBlueprint.Host (outD common arm actualArm foot attachment oldSide old newSide fresh finalArc follows twoShores)
export IGBlueprint.Host (inD depth resolved)
export IGBlueprint.Lib.N50_2Fin (Inp Every)

section Rep

/-- **63.5**. -/
def Statement : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (K : ℝ) (B : Ω → PlaneList) (_hK : narrow K) (_hB : PlaneList.law (dual K) P B),
    (∀ u ∈ H, ∀ᵐ g ∂Word.bare.field K, stoppingLaw K .bare u g ∧
      stopsExchange K .bare u g) ∧
    ∀ᵐ x ∂P, ∀ i j,
      let d := Host.mk K (B x) i j
      d.clean → ∀ s : Side,
        let A := (stoppedArm K .bare d.q d.g s).map d.inC
        A.Prefix (actualArm d s) ∧ A.finish = attachment d s ∧
          A.Prefix (d.b.arm d.j s) ∧
          (matchingAccess K .bare d.q d.g s).vertex = exchange (common d (foot d s)) ∧
          ∀ h : ℕ, pt (d.b.label h) ∈ d.D → h ≠ j →
            let v := value (InverseOn d.inC half (pt (d.b.label h)))
            let g := exchangeSigned K d.g
            (stoppedPrecedes K .bare d.g v d.q ↔
              stoppedPrecedes K (criticalPair K) g (localCoord exchange d.q) (localCoord exchange v))

end Rep

/-! ### The steps -/

/-- What 67.1 and 50.2 give at one target. -/
structure Stp (K : ℝ) (u : ℂ) (g : HField) : Prop where
  shape : properShape K .bare u g (geometricBanks K .bare u g)
  law : stoppingLaw K .bare u g
  exch : stopsExchange K .bare u g

/-- The first four clauses for one host: the first stop is the attachment. -/
structure Hit (d : Host) (s : Side) : Prop where
  pre : ((stoppedArm d.K .bare d.q d.g s).map d.inC).Prefix (actualArm d s)
  fin : ((stoppedArm d.K .bare d.q d.g s).map d.inC).finish = attachment d s
  arm : ((stoppedArm d.K .bare d.q d.g s).map d.inC).Prefix (d.b.arm d.j s)
  vertex : (matchingAccess d.K .bare d.q d.g s).vertex = exchange (common d (foot d s))

/-- The last clause for one host: a label of the common disk is before the target. -/
def Bef (d : Host) : Prop := ∀ h : ℕ, pt (d.b.label h) ∈ d.D → h ≠ d.j →
  let v := value (InverseOn d.inC half (pt (d.b.label h)))
  stoppedPrecedes d.K .bare d.g v d.q ∧
    stoppedPrecedes d.K (criticalPair d.K) (exchangeSigned d.K d.g) (localCoord exchange d.q) (localCoord exchange v)

/-- **The stops at the random targets.** The null sets of 67.1 depend on the target, so the good pairs of a target and a field must be measurable. -/
def JntStep : Prop := Inp → N63_1Fin.Open50_2 → Used66_3 → Open67_1 → Every fun d => Stp d.K d.q d.g

/-- **The first stop is the attachment.** -/
def HitStep : Prop := Inp → N63_1Fin.Open50_2 → N63_1Fin.Statement → (Every fun d => Stp d.K d.q d.g) → Every fun d => ∀ s, Hit d s

/-- **The labels of the common disk are before the target.** -/
def OrdStep : Prop := Inp → N63_1Fin.Open50_2 → N63_1Fin.Statement → Used66_3 → Open67_1 → (Every fun d => ∀ s, Hit d s) → Every Bef

/-- The steps. -/
structure All : Prop where
  jnt : JntStep
  hit : HitStep
  ord : OrdStep

end IGBlueprint.Lib.N63_5Fin
