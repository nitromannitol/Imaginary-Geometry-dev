import IGBlueprint.Lib.N78_MhdDef

/-! # Node 78.1, `means_exist`: the two facts on the held value which the other leaves use

`HeldUnique p` is `heldValue_unique` and `HeldHarm p` is `held_harmonic` of `IGBlueprint/QScratch/MeansFlowRoot.lean` (commit 43f34445) for one `p`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3

/-- At each point the held mean has at most one value. -/
def HeldUnique (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool), HeldPath I A second → ∀ (x : ℂ) (y y' : ℝ),
    HeldValueAt p I A second x y → HeldValueAt p I A second x y' → y = y'

/-- The held mean is harmonic off the held path. -/
def HeldHarm (p : PairParameters) : Prop :=
  ∀ (I : AnnularCut), I.marked → ∀ (j : Bool) (F A : Curve), HeldCross I j F A → ∀ o : OuterObservation,
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j))

end IGBlueprint.Lib.N78_Mua
