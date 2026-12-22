import IGBlueprint.Lib.N47_2FinStm
import IGBlueprint.Lib.N47_2FinFuse
import IGBlueprint.Lib.N47_2FinSpa
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N47_2FinPas
import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N47_2FinCov

/-!
# Node 47.2: the statement from the steps which are still open

`Rest` lists the steps without a proof at the time of writing. `statement_of_rest` puts the proved steps into `statement_of`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N47_2Fin

/-- The steps which are still open. -/
structure Rest : Prop where
  band : BandStep
  walk : WalkStep
  fill : FillStep
  piece : PieceStep
  law : LawStep
  tip : TipStep

/-- **The statement from the open steps and the two open inputs.** -/
theorem statement_of_rest (S : Rest) (h35 : Open35_3) (h42 : Open42_2) : Statement :=
  statement_of
    { fuse := fuseStep, span := spanStep, stable := stableStep, off := offStep, split := splitStep, pass := passStep
      edge := edgeStep, cover := coverStep, place := placeStep, band := S.band, slit := slitStep, walk := S.walk
      fill := S.fill, piece := S.piece, law := S.law, tip := S.tip } h35 h42

end IGBlueprint.Lib.N47_2Fin
