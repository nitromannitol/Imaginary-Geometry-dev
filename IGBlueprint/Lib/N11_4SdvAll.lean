import IGBlueprint.Lib.N11_4SdvGood
import IGBlueprint.Lib.N11_4SdoOkv
import IGBlueprint.Lib.N11_4SdyFin
import IGBlueprint.Lib.N11_4ScaFin
import IGBlueprint.Lib.N11_4SdjFin
import IGBlueprint.Lib.N11_4SdeMid

/-! # Node 11.4: the walk side, from the middle of a side alone

`arrPart`: **the end of a side**. `openParts_of`: the four parts of one walk, from the middle. `walkFor_of_mid`: **`WalkFor` from the middles of the two walks.** -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Sdv
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sde

/-- **The end of a side**, for both walks. -/
theorem arrPart {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) : ArrPart N11_4Gek.AdmUsedK i k p :=
  N11_4Sdo.arrPart_of_good hk hp (N11_4Sdy.stayStep i k p hk hp h1) (goodStepV_all hk hp h1)

/-- The four parts of one walk, from the middle. -/
theorem openParts_of {i : Bool} (h : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA N11_4Gek.AdmUsedK i k p) : OpenParts i where
  dep := fun _ _ hk hp h1 => N11_4Sca.depPart i hk hp h1
  mid := h
  arr := fun _ _ hk hp h1 => arrPart hk hp h1
  join := fun k p hk hp h1 => N11_4Sdj.joinPart i k p hk hp h1

/-- **The walk side of node 11.4 from the middle of a side.** -/
theorem walkFor_of_mid (h₁ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA N11_4Gek.AdmUsedK true k p)
    (h₂ : ∀ k p, ordinary k → p.valid → p.one = none → MidPartA N11_4Gek.AdmUsedK false k p) : R11w.Jn.WalkFor N11_4Gek.AdmUsedK :=
  walkFor_of_open (openParts_of h₁) (openParts_of h₂)

end IGBlueprint.Lib.N11_4Sdv
