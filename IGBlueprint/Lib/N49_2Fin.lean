import IGBlueprint.Lib.N49_1Fin
import IGBlueprint.Lib.N49_2FinNstGra
import IGBlueprint.Lib.N49_2FinUnn
import IGBlueprint.Lib.N49_2FinPjs
import IGBlueprint.Lib.N49_2FinShf
import IGBlueprint.Lib.N49_2FinOrd
import IGBlueprint.Lib.N49_2FinUnq
import IGBlueprint.Lib.N49_2FinTim
import IGBlueprint.Lib.N49_2FinSml
import IGBlueprint.Lib.N49_2FinPck
import IGBlueprint.Lib.N49_2FinCov
import IGBlueprint.Lib.N49_2FinMkrMkv
import IGBlueprint.Lib.N49_2FinMkrRml
import IGBlueprint.Lib.N49_2FinMkrMov
import IGBlueprint.Lib.N49_2FinMkrCst
import IGBlueprint.Lib.N49_2FinTgrCut
import IGBlueprint.Lib.N49_2FinTgrTar
import IGBlueprint.Lib.N49_2FinTgrPhs
import IGBlueprint.Lib.N49_2FinTgrDet

/-!
# Node 49.2

`n49_2_of`: the statement `Stm49_2` from the exact statements of 34.2, 34.3, 34.4 and 35.3. They enter through 36.2
(the graph and its order rule) and 49.1 (the plain filling), and 35.3 also gives the law of the branches of the root. All steps of
`N49_2FinDefs` are proved.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open35_3)

/-- All steps, from the steps of 36.2. -/
theorem steps_of (S : N36_2Fin.Steps) : Steps :=
  have hs := N49_1Fin.sortStep S
  have hf := N49_1Fin.fineStep S.h35
  have hw := N49_1Fin.wholeStep S.h35
  have hF := fineRStep S.h35
  { h35 := S.h35, sc := N49_1Fin.scaleStep, fineP := hf, measP := N49_1Fin.ruleMeas, fine := hF, markov := markovR S.h35, move := moveR,
    shift := shiftR, chart := chartR, rmeas := ruleMeasR, mmeas := mapMeasR S.h35, sort := hs, dom := N49_1Fin.domStep hf hw,
    block := N49_1Fin.blockStep, law := lawStep, time := timeStep hF, cov := covStep S.h35, scale := scaleR, compose := composeStep,
    small := smallStep, union := unionStep, ord := ordStep, proj := projStep, uniq := uniqStep, path := pathStep, inj := injStep,
    cutf := cutField, pick := pickStep ruleMeasR hF, target := targetR, phys := physR }

/-- **Node 49.2.** Open inputs: 34.2, 34.3, 34.4, 35.3. -/
theorem n49_2_of (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : Open35_3) : Stm49_2 :=
  repaired (steps_of (N49_1Fin.steps36 h2 h3 h4 h35))

end IGBlueprint.Lib.N49_2Fin
