import IGBlueprint.S77Support
import IGBlueprint.Lib.N78_2Node
import IGBlueprint.Lib.N79_1DkfTop

/-! Lemma 78.2 in the form that the parts of node 79.1 take it. -/

open MeasureTheory

namespace IGBlueprint.Lib.N79_1Dkm

theorem h78_proved : N79_1Dkf.N78_2 := by
  intro I p hp hI hs hm P Q
  exact Root782.n78_2 I p hp hI hs hm
    (fun q hq => (n77_3 q 0 0 hq (by norm_num) (by norm_num)).2.2) P Q

end IGBlueprint.Lib.N79_1Dkm
