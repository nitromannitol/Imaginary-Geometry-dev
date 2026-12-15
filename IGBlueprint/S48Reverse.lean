import IGBlueprint.S57Rooted
import IGBlueprint.S70Range

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 48.5. Reversal in the real, signed field gauge.
The reciprocal field and target maps are in jordanFilling. -/
theorem n48_5 (K : ℝ) (hK : narrow K) :
    realCritical K ∧ stoppedFilling K (criticalPair K) (pairedFill K) ∧
    stoppedFilling K .bare (plainFill K) ∧
    (∀ᵐ g ∂Word.bare.field K,
      ((plainFill K g).rev.map exchange) = pairedFill K (reverseSigned K g)) ∧
    (∀ᵐ g ∂(criticalPair K).field K,
      ((pairedFill K g).rev.map exchange) = plainFill K (reverseSigned K g)) := by
  sorry

def interiorCode (K : ℝ) (w : Word) (z : SeedList) (g : HField) :=
  fun i (s : Side) =>
    (stoppedArm K w (z i) g s).through (frontier half)

def tourTargets (K : ℝ) (w : Word) (v : Sph) (g : HField) :=
  (treeFill K w g,targetBranch K w v g)

/-- 56.9. The target is prescribed. The interior code does
not retain a choice of later boundary continuation. -/
theorem n56_9 (K : ℝ) (w : Word) (z : SeedList)
    (hK : narrow K) (hw : w.stoppedProfile K) (hz : inHalf z) :
    Recovers (w.field K) (interiorCode K w z) (treeFill K w) ∧
    Recovers (w.field K) (stoppedCode K w z) (treeFill K w) ∧
    ∀ v ∈ closure half, Recovers (w.field K) (interiorCode K w z) (tourTargets K w v) := by
  sorry

end IGBlueprint
