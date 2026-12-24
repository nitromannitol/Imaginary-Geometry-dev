import IGBlueprint.Lib.N79_1HitFirstTransferLands
import IGBlueprint.Lib.N79_1HitFirstTransferBad

/-! # Node 79.1, `FirstTransfer` from its three open statements (igx-s3)

`LandsFibre` (`FirstTransferLands`), `BadNull` (`FirstTransferBad`) and the two facts over group L's tree are put into
`firstTransfer_of_parts`. Left as hypotheses: `ClosingUnique`, `FirstStartClosing` and `TailCovers`. -/

set_option autoImplicit false

namespace IGBlueprint.Root79Line2

open IGBlueprint IGBlueprint.Root79Transport

theorem goodLines (p : PairParameters) (hp : p.good) : GoodLines p := fun I hI =>
  ⟨IGBlueprint.QLines.gaussian_prob p I hI.1, IGBlueprint.Lib.N79_1Dkm.linesGiven hp I hI.1 hI.2.1⟩

theorem goodLevel (p : PairParameters) (hp : p.good) : GoodLevel p := fun _ hI n hn => by
  obtain ⟨F, hF, h⟩ := IGBlueprint.Lib.N79_1Dkf.levelLines IGBlueprint.Lib.N79_1Dkm.linesTrue hp hI.1 hI.2.1 true n hn
  exact ⟨F, hF, h.mono fun _ x => ⟨x.1, x.2.1⟩⟩

theorem firstTransfer_of_three (p : PairParameters) (hp : p.good) (hU : ClosingUnique) (hS : FirstStartClosing p)
    (hC : TailCovers p) : FirstTransfer p :=
  firstTransfer_of_parts p (goodLines p hp) (goodLevel p hp) hU hS hC (landsFibre p hp) (badNull p hp)

#print axioms firstTransfer_of_three

end IGBlueprint.Root79Line2
