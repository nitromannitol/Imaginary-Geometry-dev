import IGBlueprint.Lib.N79_1HitFirstTransferRoot
import IGBlueprint.Lib.N79_1DkfGph
import IGBlueprint.Lib.N79_1DkmTop
import IGBlueprint.Lib.N80_5FinStbMea

/-! The two tree facts that the root of `FirstTransfer` takes. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2
open IGBlueprint AnnularCut MeasureTheory

theorem goodLines_of (p : PairParameters) (hp : p.good) : GoodLines p := fun I hI =>
  ⟨IGBlueprint.Lib.N80_5FinStb.gaussian_prob p hI.1, IGBlueprint.Lib.N79_1Dkm.linesGiven hp I hI.1 hI.2.1⟩

theorem goodLevel_of (p : PairParameters) (hp : p.good) : GoodLevel p := by
  intro I hI n hn
  obtain ⟨F, hF, h⟩ := IGBlueprint.Lib.N79_1Dkf.levelLines IGBlueprint.Lib.N79_1Dkm.linesTrue hp hI.1 hI.2.1 true n hn
  exact ⟨F, hF, h.mono fun _ hh => ⟨hh.1, hh.2.1⟩⟩

end IGBlueprint.Root79Line2
