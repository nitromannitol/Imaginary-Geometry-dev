import IGBlueprint.S31SamplesData
import IGBlueprint.Lib.N31_4
import IGBlueprint.Lib.N31_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {Ω : Type} [MeasurableSpace Ω] {U : Window}

/-- 31.3. w is arbitrary in the determination statement. Use
all dyadic seeds for the simultaneous comparison of local heights. -/
theorem n31_3 (P : Measure Ω) (m : ℂ → ℝ) (k θ : ℝ) (z w : ℕ → ℂ)
    (a : TreeSample U Ω) (ha : a.valid P m k θ z w) :
    Recovers P (a.observedAt z) (a.additional w) ∧
    (range w = dyadicSeeds U → ∀ b : TreeSample U Ω, b.valid P m k θ z w →
      a.observedAt z =ᵐ[P] b.observedAt z → ∀ᵐ x ∂P, a.heightTest b w k x) := by
  exact Lib.N31_3Fin.n31_3 P m k θ z w a ha

/-- 31.4. A random constant, with arbitrary dependence on the fields. -/
theorem n31_4 (P : Measure Ω) (m : ℂ → ℝ) (hu : properMean U m)
    (h g : Ω → Fld U) (hh : GFF P h m) (hg : GFF P g m)
    (hc : ∀ᵐ x ∂P, ∃ c, h x = shift (g x) c) :
    h =ᵐ[P] g := by
  exact Lib.N31_4.pinning P m hu h g hh hg hc

end IGBlueprint
