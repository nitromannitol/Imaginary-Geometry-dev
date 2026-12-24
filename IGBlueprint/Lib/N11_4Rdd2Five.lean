import IGBlueprint.Lib.N11_4Rdd2Top
import IGBlueprint.Lib.N11_4Rdd2Rec
import IGBlueprint.Lib.N11_4Rdd2Mid
import IGBlueprint.Lib.N11_4GekTop

/-! # Node 11.4: `RedrawFor` from the five parts which are open

`N11_4Rdd2Top` with `RecPart` proved (`N11_4Rdd2Rec`) and with `MidPartA` for `MidPart` (`N11_4Rdd2Mid`): the good set of the middle need
only be analytic. `redrawFor_of_five` for the labels `AdmUsed`, `redrawForK_of_five` for the labels `AdmUsedK`, which satisfy `Kept` too. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint IGBlueprint.Lib IGBlueprint.R11w IGBlueprint.Lib.N11_4Geo

/-- **`RedrawFor` from five parts**, for any condition on the labels which contains `Admissible`. -/
theorem redrawFor_of_open {Adm : Profile → ℝ → Scheme → Prop} (hAdm : ∀ {p L A}, Adm p L A → Root11_4R.Admissible p L A)
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPart Adm k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA Adm k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart Adm k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart Adm k p)
    (h₅ : ∀ k p, ordinary k → p.valid → p.one = none → LivePart Adm k p) : Jn.RedrawFor Adm :=
  redrawFor_of hAdm h₁ (fun k p hk hp hw => midPart_of_ana (h₂ k p hk hp hw)) h₃ h₄ (fun p _ _ => recPart hAdm p) h₅

/-- The five open parts for the labels `AdmUsed`. -/
theorem redrawFor_of_five
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPart AdmUsed k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA AdmUsed k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart AdmUsed k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart AdmUsed k p)
    (h₅ : ∀ k p, ordinary k → p.valid → p.one = none → LivePart AdmUsed k p) : Jn.RedrawFor AdmUsed :=
  redrawFor_of_open (fun h => h.1.redraw) h₁ h₂ h₃ h₄ h₅

/-- The five open parts for the labels which satisfy `Kept` as well; there are such labels (`N11_4Gek.schemeKept`). -/
theorem redrawForK_of_five
    (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → DepPart N11_4Gek.AdmUsedK k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA N11_4Gek.AdmUsedK k p)
    (h₃ : ∀ k p, ordinary k → p.valid → p.one = none → ArrPart N11_4Gek.AdmUsedK k p)
    (h₄ : ∀ k p, ordinary k → p.valid → p.one = none → JoinPart N11_4Gek.AdmUsedK k p)
    (h₅ : ∀ k p, ordinary k → p.valid → p.one = none → LivePart N11_4Gek.AdmUsedK k p) : Jn.RedrawFor N11_4Gek.AdmUsedK :=
  redrawFor_of_open (fun h => h.used.1.redraw) h₁ h₂ h₃ h₄ h₅

end IGBlueprint.Lib.N11_4Rdd2
