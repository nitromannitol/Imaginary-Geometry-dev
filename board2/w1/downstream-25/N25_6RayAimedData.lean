import IGBlueprint.Lib.N25_6RayAimedRead
import IGBlueprint.Lib.N25_6ActualAimed

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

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
