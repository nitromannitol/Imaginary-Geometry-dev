import IGBlueprint.S68OrderData
import IGBlueprint.S48ConcatData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def criticalProduct (K : ℝ) (w : Word) (u : ℂ) :=
  Conditional (w.field K) (geometricBanks K w u) id fun Z M =>
    ∃ D, coverGraphs K w u Z D M ∧ ∀ C ∈ Z.disks, criticalDisk K (D C)

def fourIntervals (K : ℝ) (w : Word) :=
  ∀ s : Side, ∃ r ≥ 0, ∀ x ≥ 0,
    w.cum s x = if x < r then 0 else crit K

structure IntersectionHost where
  upper : Chamber
  lower : Chamber
  common : Chamber
  word : Word
  arg : ℂ → ℝ

namespace IntersectionHost

def actual (B : IntersectionHost) (K : ℝ) (u : ℂ) (g : HField) :=
  let X := fullLift K .bare u g
  let P := coverIn u
  let C := B.common
  ∃ F : SphereMap,
  let h := coordField hWin (localCoord (P ∘ F)) B.arg (chi K) g
  IsComp (B.upper.U ∩ B.lower.U) C.U ∧ B.upper.U ≠ B.lower.U ∧
  C.U ⊆ half ∧ pt 0 ∉ C.U ∧
  StripChart F C.U C.enter C.leave ∧ Lift H (localCoord (P ∘ F)) B.arg ∧
  B.word.ordered ∧ fourIntervals K B.word ∧
  C.piece X = (jointGraph ((K,B.word),h)).map F ∧
  ∀ D ∈ (geometricBanks K .bare u g).disks, Disjoint D.U C.U → C.last X ≤ D.first X

end IntersectionHost

def sameReturnTails (K : ℝ) (w : Word) (z : SeedList) (u : ℂ) (g : HField) :=
  ∀ s : Side, ∀ r : ℝ, 0 < r → ∃ j,
    (stoppedArm K w (z j) g s).sharesEarly (stoppedArm K w u g s) (pt '' Metric.ball u r)

end IGBlueprint
