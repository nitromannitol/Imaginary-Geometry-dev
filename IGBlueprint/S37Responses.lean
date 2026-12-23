import IGBlueprint.S37ResponsesData
import IGBlueprint.SlitViews
import IGBlueprint.Lib.N37_4FinBnkAll

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace SlitFace

variable {U : Window}

end SlitFace

/-- 37.4. First a single real mark, hence a product of
component responses. Mix over that mark for unmarked data. -/
theorem n37_4 {p : Seed} {U : Window} {Ω : Type} [MeasurableSpace Ω]
    (d : ConeSample p U Ω) (m : ℂ → ℝ) (P : Measure Ω) (hd : d.valid P m) :
    let Y := fun x => (d.second x,d.h x)
    ∃ (L : OpenPath → Measure Ray) (K : Ray → Measure (MaxPair U)),
      Given P d.seen d.first L ∧ Given P d.first Y K ∧
      (∀ᵐ a ∂P.map d.first, SlitFace.system p (d.θ 0) (d.θ 1) a (K a)) ∧
      Given P d.seen Y (fun z => (L z).bind K) := by
  exact Lib.N37_4Fin.n37_4 d m P hd

end IGBlueprint
