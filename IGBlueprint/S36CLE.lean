import IGBlueprint.S36CLEData
import IGBlueprint.S35Targets
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N36_3Final

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Excursion

variable (K : ℝ) (z : SeedList) (h : HField)

end Excursion

/-- 36.3. Count each complete loop once, even when many probes
record it. The full-probability event works for every diameter. -/
theorem n36_3 (K : ℝ) (hK : narrow K) (U : Window) (x y : Sph)
    (f : SphereMap) (hf : StripChart f (onSphere U) x y)
    (hb : Bornology.IsBounded (points U)) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ h ∂(cleWord K).field K,
      (∀ a : Excursion, a.occurs K z h → ∃! l, a.completes K z h l) ∧
      ∀ ε : ℝ, 0 < ε →
        {c ∈ fullCLE K z f h | ε ≤ Metric.diam c.finiteTrace}.Finite := by
  exact Lib.N36_3.n36_3 n35_3 n36_2 K hK U x y f hf hb z hz

end IGBlueprint
