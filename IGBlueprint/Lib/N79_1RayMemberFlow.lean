import IGBlueprint.S28Graph
import IGBlueprint.Lib.N79_1RayMember

/-!
The member of the local ray of node 79.1, with the plane graph property taken from 28.3. It is apart from
`N79_1RayMember` because the modules below 28.3 declare the data of node 77, which the root of 79.1 declares itself.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1

open IGBlueprint

/-- **A member.** The plane graph property is 28.3, so this rests on the external results which 28.3 cites. -/
theorem ray_member (q : ℝ) (hq : flowing q) (c z : ℂ) {d e ε : ℝ} (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) :=
  ray_member_of_planeGraph q hq (n28_3 q 0 0 hq (flow_zero hq)).2.2.1 c z hz h1 h2

end IGBlueprint.Lib.N79_1
