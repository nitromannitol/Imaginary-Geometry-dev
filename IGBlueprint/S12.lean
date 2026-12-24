import IGBlueprint.S12Data
import IGBlueprint.StripFactor
import IGBlueprint.Lib.N12_1Fin
import IGBlueprint.Lib.N11_4Nodes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 12.1. Taking the two inputs equal yields triviality for each input.
Agreement is tested on the completed joint germ under the sum law. -/
theorem n12_1 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    (∀ x y, Middle x → Middle y → SameStubs x y →
      GermAndLimit (p.K k x) (p.K k y) jWalk ∧
      ∀ n, GermAndLimit (p.runLaw k n x) (p.runLaw k n y) jRun) ∧
    ∀ s t, usable s → usable t → SameStubs s.1 t.1 → SameStubs s.2 t.2 →
      GermAndLimit (p.redraw k s) (p.redraw k t) J := by
  exact Lib.N12_1Fin.n12_1 k hk p hp hw

/-- 12.2. Only invariance of the marginal is assumed. The walks include
the first pass, even when it differs from the exposed shield. -/
theorem n12_2 (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields) := by
  exact Lib.N11_4.node12_2 k hk p hp hw ν A hA hs

end IGBlueprint
