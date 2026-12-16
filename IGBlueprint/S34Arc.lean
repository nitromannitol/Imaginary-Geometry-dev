import IGBlueprint.S21Entrance
import Mathlib.Topology.EMetricSpace.BoundedVariation
import IGBlueprint.Lib.ArcSeparated

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- On the dense observation times a short angle interval survives
under the inverse transition. Its lift comes from F(z)/z, positive
at zero. No boundary differential equation on a collision set. -/
def backwardArc (w v : ℝ → ℝ) (s t : ℝ) (e : Side) :=
  let F := radialInv (fun u => w (s+u)) (t-s).toNNReal
  let l := logRatio D F (s-t)
  ∃ δ : ℝ, 0 < δ ∧
    let I := {x | e.sign*(x-v t) ∈ Ioo 0 δ}
    ContinuousOn F (D ∪ cis '' I) ∧ MapsTo F (cis '' I) circle ∧
    ∃ y : ℝ → ℝ, ContinuousOn y I ∧ ∀ x ∈ I,
      cis (y x) = F (cis x) ∧
      Tendsto (fun z => x+(l z).im) (𝓝[D] (cis x)) (𝓝 (y x)) ∧
      0 ≤ e.sign*(y x - v s)

def separatorODE (I : Set ℝ) (w v : ℝ → ℝ) :=
  ContinuousOn w I ∧ ContinuousOn v I ∧
  ∀ t ∈ I, w t - v t ∈ Icc 0 fullTurn ∧
    (w t - v t ∈ Ioo 0 fullTurn →
      HasDerivWithinAt v (-Real.cot ((w t - v t)/2)) I t)

/-- 34.1. Works on compact or noncompact intervals, including
a one-sided time endpoint when present. -/
theorem n34_1 (I : Set ℝ) (w v : ℝ → ℝ) (hI : OrdConnected I)
    (hs : separatorODE I w v) (T : Set ℝ) (hd : T ⊆ I) (hc : I ⊆ closure T)
    (hl : ∀ u ∈ I, ∀ e : Side, w u - v u = e.select 0 fullTurn →
      ∃ N ∈ 𝓝 u, ∀ s ∈ T ∩ N, ∀ t ∈ T ∩ N, s < t → backwardArc w v s t e) :
    LocallyBoundedVariationOn v I := by
  exact Lib.n34_1_of_flow I w v hI hs T hd hc hl
    (fun s t hst hw e h => Lib.backwardArc_flow w v s t hst hw e h)

end IGBlueprint
