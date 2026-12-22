import IGBlueprint.Lib.N27_4_CutData
import IGBlueprint.Lib.N27_4_ReturnInj

/-! The branch of a pasted curve in a pocket is a return branch (Node 27.4, card 102). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

structure ReturnBranch (p : Pocket) (B Q : Stage) : Prop where
  physical : InnerStage B
  generated : Q.generated
  driver : Continuous Q.W
  start : Q.W 0 = 0
  life : Q.life = ⊤
  inj : Function.Injective Q.η
  inside : B.path.trace ⊆ p.chart '' closure half
  read : B.path.map (InverseOn p.chart (closure half)) = Q.path

theorem returnBranch_of_follows {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (h0 : p.first = 0) (h1 : p.last = 1) (hc : halfChord c)
    {B Q : Stage} (hb : InnerStage B) (hf : p.follows B.path) (he : Q.path = p.branch B.path)
    (hg : Q.generated) (hW : Continuous Q.W) (hW0 : Q.W 0 = 0) (hl : Q.life = ⊤) :
    ReturnBranch p B Q := by
  obtain ⟨q1, q2⟩ := branch_path_of_pocket hp h0 h1 hc hb.2.2.2.2.2.1 hb.2.2.2.2.1 hf
  exact ⟨hb, hg, hW, hW0, hl,
    injective_eta_of_branch hp hb.2.2.2.2.1 hf he.symm hg hW hW0 hl, q1, q2.symm.trans he.symm⟩

end IGBlueprint.Lib.N27_4
