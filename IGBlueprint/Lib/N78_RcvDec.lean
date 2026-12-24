import IGBlueprint.Lib.N78_RcvEnd
import IGBlueprint.Lib.N78_Dec

/-!
# Node 78.1: `trueDec_measurable` and `decor_exists` without hypotheses
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Rcv

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Dec

variable {p : PairParameters} {P : Measure DirectedPair}

theorem trueDec_measurable (hp : p.good) (hP : OrderedResampling p P) (e : Exp) (S : Source p P e) :
    let Q := S.μ.map (fun ω => (S.X ω, S.Γ ω))
    NullMeasurableSet (baseSet e) Q ∧ AEMeasurable (linesOf e) (Q.restrict (baseSet e)) ∧
      AEMeasurable (Datum.trueDec p e) ((Q.restrict (baseSet e)).map (linesOf e)) :=
  trueDec_measurable_of midSeen hp hP e S

variable (p P)

theorem decor_exists (hp : p.good) (hP : OrderedResampling p P) :
    ∃ δ : Decor, (∀ e, Measurable (δ e)) ∧ Measurable δ.field ∧ TrueData p P δ :=
  decor_exists_of p P midSeen hp hP

end IGBlueprint.Lib.N78_Rcv
