import IGBlueprint.S66Proper
import IGBlueprint.S63Host
import IGBlueprint.S51Tour

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The range in the stopped-order theorem. The upper bound
is the adjacent avoidance threshold for the counterflow. -/
def Word.stoppedProfile (w : Word) (K : ℝ) :=
  w.legal ∧ ∀ e r, 0 ≤ r → w.cum e r ∈ Ioo (-2) (avoid K)

structure StopAccess where
  time : ℝ
  sheet : ℤ
  vertex : Sph
  shore : Side
  child : Curve
  continuing : Curve
  reading : ℝ
  deriving Nonempty

instance : MeasurableSpace StopAccess := observed fun a : StopAccess =>
  (a.time,a.sheet,a.vertex,a.shore,a.child,a.continuing,a.reading)

namespace StopAccess

def isMatching (a : StopAccess) (K : ℝ) (w : Word) (e : Side) (X : Curve) :=
  let x := (value a.vertex).re
  a.shore = e ∧ a.time ∈ Ioo 0 1 ∧ X.run a.time = a.vertex ∧
  a.vertex = realPt x ∧ x ∈ e.ray ∧ x ∉ w.breaks ∧
  a.reading = -(w.cum e |x|) * lam K ∧
  a.child.start = a.vertex ∧ a.child.finish = pt 0 ∧
  a.continuing.start = a.vertex ∧ a.continuing.finish = pole ∧
  a.child.trace ⊆ closure e.physicalRay ∧
  a.continuing.trace ⊆ closure e.physicalRay ∧
  a.child.trace ∩ a.continuing.trace = {a.vertex}

end StopAccess

/-- Continue the inward witnesses in the original outward hub,
retaining the lifted section. The prefix on the receiving colour
ends at the first matching access rather than the first return
of the physical point. -/
def stoppedBank (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  (geometricBanks K w u g s).map (coverIn u)

def stopCandidates (K : ℝ) (w : Word) (u : ℂ) (g : HField)
    (s : Side) (X : Curve) :=
  {a : StopAccess | a.isMatching K w s X ∧
    ∃ t ∈ Ioo (0 : ℝ) 1,
      let v := (geometricBanks K w u g s).run t
      a.vertex = coverIn u v ∧ lapOf v ∈ Ioo (a.sheet : ℝ) (a.sheet+1) ∧
      (X.part 0 a.time) = ((geometricBanks K w u g s).part 0 t).map (coverIn u)}

def matchingAccess (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  let X := stoppedBank K w u g s
  Classical.epsilon fun a : StopAccess =>
    a ∈ stopCandidates K w u g s X ∧
      IsLeast (StopAccess.time '' stopCandidates K w u g s X) a.time

def stoppedArm (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) :=
  (stoppedBank K w u g s).part 0 (matchingAccess K w u g s).time

def stoppingLaw (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ∀ s : Side,
    let X := stoppedBank K w u g s
    let a := matchingAccess K w u g s
    let A := stopCandidates K w u g s X
    a ∈ A ∧ IsLeast (StopAccess.time '' A) a.time ∧
      ∃ t ∈ Ioo (0 : ℝ) 1,
        let Y := (geometricBanks K w u g s).part 0 t
        Y.Simple ∧ Y.map (coverIn u) = stoppedArm K w u g s

def stopsExchange (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let v := localCoord exchange u
  ∀ s : Side, stoppedArm K (w.complement K) v (exchangeSigned K g) s.opp =
    (stoppedArm K w u g s).map exchange

/-- 67.1. The candidate carries the child and continuing intervals
and the original lift separately from its projected landing. -/
theorem n67_1 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) :
    (w.complement K).stoppedProfile K ∧
    HasLawOn (w.field K) (exchangeSigned K) ((w.complement K).field K) ∧
    ∀ᵐ g ∂w.field K, stoppingLaw K w u g ∧ stopsExchange K w u g := by
  sorry

def stoppedLoop (K : ℝ) (w : Word) (u : ℂ) (g : HField) (E : Curve) :=
  ((stoppedArm K w u g .right).join E).join (stoppedArm K w u g .left).rev

def exteriorClose (K : ℝ) (w : Word) (u : ℂ) (g : HField) (E : Curve) :=
  E.start = (stoppedArm K w u g .right).finish ∧
  E.finish = (stoppedArm K w u g .left).finish ∧
  E.openTrace ⊆ halfᶜ ∧ pt 0 ∈ E.trace ∧ pole ∉ E.trace

def stoppedPrecedes (K : ℝ) (w : Word) (g : HField) (u v : ℂ) :=
  ∃ E, exteriorClose K w v g E ∧ (stoppedLoop K w v g E).winds u 1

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
  sorry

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
        B.finish = pt 0 ∧ B.trace ⊆ closure s.physicalRay ∧
        ∀ y ∈ X.trace ∩ s.physicalRay, y ∈ B.trace) ∧
      ∀ E, exteriorClose K w u g E → ∀ z ∈ H,
        let Y := stoppedLoop K w u g E
        pt z ∉ Y.trace → ∀ v ∈ A.times (pt z),
          Y.winds z (if v < t then 1 else 0) := by
  sorry

end IGBlueprint
