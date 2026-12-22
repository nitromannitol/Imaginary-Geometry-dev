import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N62_4StageGraph

/-! A pair of rational times for the two reference stages (Node 27.4, definitions of card 204). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

structure RefCut (k : ℝ) (e : Side) (g : GatePair) where
  u : ℚ
  v : ℚ
  hu : 0 < (u : ℝ)
  hv : 0 < (v : ℝ)

namespace RefCut
variable {k : ℝ} {e : Side} {g : GatePair} (z : RefCut k e g)
def s := (z.u : ℝ).toNNReal
def t := (z.v : ℝ).toNNReal

include z in
theorem times : 0 < z.s ∧ 0 < z.t :=
  ⟨Real.toNNReal_pos.mpr z.hu, Real.toNNReal_pos.mpr z.hv⟩

def A (z : RefCut k e g) (h : HField) := N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h)
def B (z : RefCut k e g) (h : HField) := N62_4.uniformStageGraph
  ((k, refWordR k (e.sign * g.height k)), shift h (-(e.sign * g.height k)))
end RefCut

end IGBlueprint.Lib.N27_4
