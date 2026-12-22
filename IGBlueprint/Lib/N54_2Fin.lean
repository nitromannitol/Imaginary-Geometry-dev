import IGBlueprint.Lib.Stm54_2
import IGBlueprint.Lib.N54_2FinOne
import IGBlueprint.Lib.N54_2FinCnt

/-!
# Node 54.2: maximal folds of an ordinary conical source

`n54_2`: the frozen statement, without hypotheses.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N54_2Fin

open IGBlueprint

/-- **Node 54.2.** -/
theorem n54_2 : IGBlueprint.Lib.Stm.n54_2 :=
  n54_2_from (fun _ hp hk => order_step hp hk) (fun _ hp hk => height_step hp hk) count_step
    (fun _ hp hk hr => first_step hp hk hr) (fun _ hp hk => zero_one_step hp hk) (fun _ hp hk => over_step hp hk)
    fun _ hp hk => under_step hp hk

end IGBlueprint.Lib.N54_2Fin
