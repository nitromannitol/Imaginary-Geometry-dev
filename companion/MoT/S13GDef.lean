import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N76_1FinTransport
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.Lib.N80_4FinChn
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.Anc3Def

/-!
# 13.G: the word `Rule`

The words which are used in one part only stand in that part, each with a docstring.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace MoT.S13G

open MoT.Anc

/-- The rule `R` gives back almost every field of the class of 3.3 (locally a GFF plus a continuous function) from its area, in all dilated charts. -/
def Rule (γ : ℝ) (R : Measure ℂ → HField) : Prop := Measurable R ∧ ∀ μ : Measure HField, LocGFF hWin μ → ∀ᵐ h ∂μ, ∀ a : ℝ, 0 < a →
  R (qArea γ (chg γ hWin (mulChart a) h)) = chg γ hWin (mulChart a) h

end MoT.S13G
