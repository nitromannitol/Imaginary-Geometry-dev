import IGBlueprint.Lib.N27_4_RefCutData
import IGBlueprint.Lib.N27_4_JointView
import IGBlueprint.Lib.N27_4_LinkFacts

/-! The joint chart at a cut of the reference pair (Node 27.4, card 204). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

namespace RefCut

variable {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)

def lo (h : HField) := jointLo (z.A h) (z.B h) z.s z.t

def hi (h : HField) := jointHi (z.A h) (z.B h) z.s z.t

def f (h : HField) := jointF (e.select g.y g.x) (e.select g.x g.y)
  (z.A h) (z.B h) z.s z.t

def angle (h : HField) := jointAngle (e.select g.y g.x) (e.select g.x g.y)
  (z.A h) (z.B h) z.s z.t

structure Carrier (G : Set HField) (L R : HField → Curve) : Prop where
  meas : MeasurableSet G
  measA : Measurable (z.A)
  measB : Measurable (z.B)
  measL : Measurable L
  measR : Measurable R
  good : ∀ h ∈ G, InnerStage (z.A h) ∧ InnerStage (z.B h) ∧
    ActiveCapSep (z.A h) (z.B h) z.u z.v ∧ z.lo h < z.hi h ∧
    L h = (z.A h).liftedFuture z.s ∧ R h = (z.B h).liftedFuture z.t ∧
    ((z.A h).reword (refWordL k (e.sign * g.height k)) z.s).ready ∧
    ((z.B h).reword (refWordR k (e.sign * g.height k)) z.t).ready

theorem view (hg : g.ordered k e) {G : Set HField} {L R : HField → Curve}
    (hc : z.Carrier G L R) {h : HField} (hh : h ∈ G) :
    JointView (z.A h) (z.B h) z.s z.t
      (e.select g.y g.x) (e.select g.x g.y) (z.f h) (z.angle h) := by
  obtain ⟨g1, g2, g3, g4, -⟩ := hc.good h hh
  exact joint_view g1 g2 g3 (ordered_select hg) g4

end RefCut

end IGBlueprint.Lib.N27_4
