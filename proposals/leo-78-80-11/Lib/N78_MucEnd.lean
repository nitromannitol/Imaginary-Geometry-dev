import IGBlueprint.Lib.N78_MucPkt
import IGBlueprint.Lib.N78_MuaEnd

/-!
# Node 78.1, `means_exist`: `held_aemeasurable` and `pair_aemeasurable` with the graphs proved

`ChamberAna p` (N78_MucChb), `PocketAna p` (N78_MucPkt) and `CorrAna p` (N78_MugCod family) are theorems. What is left is one value at each point:
as a hypothesis on the data (`held_aemeasurable_one`), or from `SideLowerStep` (`held_aemeasurable_low`, `pair_aemeasurable_end`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint IGBlueprint.E3

variable {p : PairParameters}

/-- **`held_aemeasurable`** (accepted new text) from one value at each point only. -/
theorem held_aemeasurable_one (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, (z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) ∧ (z.2.1.stubMark ∧ z.2.2 ∈ properCurves) ∧
      OneValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) :=
  held_aemeasurable_good (chamberAna p) (pocketAna p) j M h

/-- **`held_aemeasurable`** (accepted new text) from `SideLowerStep`. -/
theorem held_aemeasurable_low (hl : N78_Mua.SideLowerStep) (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, (z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) :=
  held_aemeasurable_one j M (h.mono fun _ hz => ⟨hz.1, hz.2, N78_Mua.heldUnique_of hl hp _ hz.1.1 _ _ hz.1.2.1⟩)

/-- **`pair_aemeasurable`** in its exact words, from `SideLowerStep`. -/
theorem pair_aemeasurable_end (hl : N78_Mua.SideLowerStep) (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2) (M.prod volume) :=
  N78_Mua.pair_aemeasurable_low hl (chamberAna p) hp M h

/-! ### Without hypotheses

`SideLowerStep` is a theorem, `N78_Mxs.sideLowerStep`. -/

/-- **`held_aemeasurable`** (accepted new text). -/
theorem held_aemeasurable_all (hp : p.good) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, (z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) ∧ z.2.1.stubMark ∧ z.2.2 ∈ properCurves) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) :=
  held_aemeasurable_low N78_Mxs.sideLowerStep hp j M h

/-- **`pair_aemeasurable`** in its exact words. -/
theorem pair_aemeasurable_all (hp : p.good) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2) (M.prod volume) :=
  pair_aemeasurable_end N78_Mxs.sideLowerStep hp M h

end IGBlueprint.Lib.N78_Muc
