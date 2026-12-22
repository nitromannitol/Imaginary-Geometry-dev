import IGBlueprint.S25InteriorData
import IGBlueprint.Lib.N25_6TerminalRayRead
import IGBlueprint.Lib.N25_6TerminalRead
import IGBlueprint.Lib.N25_6TailArc
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N25_6ActualTailArc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper N20_0 N21_3


/-- The two exact frozen landing and freshness predicates, written
locally to keep the proof dependencies before S25Interior. -/
def terminalLands (z : ℂ) (x : ℝ) (γ : Ray) : Prop :=
  ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around hWin z) γ t→
    Ray.endTime (around hWin z) γ i<t→sdist (pt (Ray.atPoint hWin z γ t)) (realPt x)<ε


def terminalFresh (z : ℂ) (s : ℝ) (γ : Ray) : Prop :=
  Ray.live (around hWin z) γ s ∧
  InjOn (Ray.atPoint hWin z γ) {t | s≤t∧Ray.live (around hWin z) γ t}∧
  ∀ t∈{t | s≤t∧Ray.live (around hWin z) γ t},s<t→
    Ray.atPoint hWin z γ t∉(Ray.front hWin z γ s).finiteTrace


def terminalRayAngle (z : ℂ) (x s : ℝ) (γ : Ray) : ℝ :=
  let e:=Ray.atClock (around hWin z) γ s
  let W := -e.U s
  let η (u:ℝ) := if u<1 then
    Ray.atPoint hWin z γ (tailClock (Ray.endTime (around hWin z) γ) s u) else (x:ℂ)
  let V (u:ℝ) := if u=0 then cis W else e.jCoord s (η u-z)
  terminalAngleRead (exteriorPhase e s (x-z)) W V η x



/-- Exact Q012 local-collar Aimed clause, written in a Lib module
that does not import the section theorem to be proved. -/
def RayAimedData (k : ℝ) (z : ℂ) (γ : Ray) (x s : ℝ) (F : SphereMap) (α : ℂ→ℝ) : Prop :=
  let V := around hWin z
  let a := Ray.atClock V γ s
  let c := Ray.front hWin z γ s
  let p := Seed.flow k 0 0
  let A := F '' half
  terminalFresh z s γ ∧ A⊆half\c.trace ∧
  (∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈c.trace) ∧
  (∀ᶠ u in 𝓝 (0:ℝ),∃ v:ℝ,F (exchange (realPt u))=realPt v) ∧
  ChordChart F A c.finish (realPt x) ∧ Lift H (localCoord F) α ∧
  (∀ t,s<t→Ray.live V γ t→pt (Ray.atPoint hWin z γ t)∈A) ∧
  Tendsto (fun u=>InverseOn F half (pt (Ray.atPoint hWin z γ u))) (𝓝[>] s) (𝓝 (pt 0)) ∧
  ∃ δ>0,∀ side:Side,∀ u∈side.ray,|u|<δ→
    Tendsto (fun w=>a.mean p s (localCoord F w-z)-chi k*α w) (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k))


end IGBlueprint.Lib.N25_6
