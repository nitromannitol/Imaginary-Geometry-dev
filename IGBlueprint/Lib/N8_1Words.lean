import IGBlueprint.Lib.N8_1StageAlign
import IGBlueprint.Lib.N8_2PassPrem

/-!
# Node 8.1, the word clause in the form used by 8.2

`N8_2Prem.N81Words k` is the first clause of the frozen `n8_1` with the S08 definitions unfolded.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N8_1Words

open IGBlueprint IGBlueprint.Lib

theorem n81Words {k : ℝ} (hk : ordinary k) : N8_2Prem.N81Words k :=
  fun _ _ hm has => N8_1StageAlign.n8_1_clause1 hk hm has

end IGBlueprint.Lib.N8_1Words
