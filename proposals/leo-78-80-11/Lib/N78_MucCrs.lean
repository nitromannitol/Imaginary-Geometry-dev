import IGBlueprint.Lib.N78_MucAsm
import IGBlueprint.Lib.N78_CrsFinUnq

/-!
# Node 78.1: the strip crossing of a given path is unique, and `held_aemeasurable` for the data which are used

`cross_one`: for a marked cut with `stubMark` and a proper full path. `held_aemeasurable_good`: the text of `held_aemeasurable` with these two clauses
added to the good data; every success outcome has them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib.N78_LshFin
open IGBlueprint.Lib.N78_CrsFin (stub_start zero_inside)

/-- What `ordered` says on the held path. -/
theorem good_held {I : AnnularCut} (hI : I.marked) {A : Curve} {second : Bool} (h : HeldPath I A second) : I.separated ∧ Good I A := by
  obtain ⟨-, hp, -⟩ := held_arm hI h
  obtain ⟨B, o⟩ := h
  refine ⟨(N78_Mhd.exists_seat hI o).1, ?_⟩
  cases second
  · obtain ⟨b1, -, b2, b3, b4, b5⟩ := o.1 true
    exact ⟨b1, b2, b3, b4, hp, fun j => b5 j false⟩
  · obtain ⟨b1, -, b2, b3, b4, b5⟩ := o.1 false
    exact ⟨b1, b2, b3, b4, hp, fun j => b5 j false⟩

/-- **The strip crossing of a proper path is unique.** -/
theorem cross_one {I : AnnularCut} (hI : I.marked) (hsm : I.stubMark) {F : Curve} (hF : F ∈ properCurves) {j : Bool} {A A' : Curve}
    (h : HeldCross I j F A) (h' : HeldCross I j F A') : A' = A := by
  obtain ⟨hsep, g⟩ := good_held hI h.1
  obtain ⟨-, g'⟩ := good_held hI h'.1
  have hn : Numbers I := ⟨hI, hsep, hsm⟩
  obtain ⟨e, he, hse, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨μ, H⟩ := banks hI hsep hsm (fun u v huv => noArc hn huv) (by rw [hse]; exact noRetrace_prefix he _)
  have s0 : I.stub.run 0 = pt 0 := by rw [hse]; exact stub_start he _
  obtain ⟨-, e1, i1⟩ := h
  obtain ⟨-, e1', i1'⟩ := h'
  have u := fun (c : Curve) (K : Set Sph) => N4_1.firstTime_mem c K
  have n1 := ends_ne H hI g e1
  have st : value (A'.run 0) = value (A.run 0) + (((0:ℤ):ℝ) * fullTurn : ℝ) * Complex.I := by
    change A.run 0 = _ at i1
    change A'.run 0 = _ at i1'
    rw [i1, i1']; simp
  rw [← liftShift_zero A]
  exact shifted H hI g g' e1 e1' (fun r hr => by rw [s0]; exact zero_inside hF (inside_unit (u _ _) (u _ _) n1 hr)) st

end IGBlueprint.Lib.N78_Muc

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Muc IGBlueprint.Lib.N78_Mua

/-- **`held_aemeasurable` with `stubMark`, the proper path and one value at each point among the good data**, from the two open graphs. -/
theorem held_aemeasurable_good {p : PairParameters} (hC : ChamberAna p) (hP : PocketAna p) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, (z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) ∧ (z.2.1.stubMark ∧ z.2.2 ∈ properCurves) ∧
      OneValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) :=
  held_aemeasurable_of hC hP j M (h.mono fun _ hz => ⟨hz.1.1, hz.1.2, fun _ hA => cross_one hz.1.1 hz.2.1.1 hz.2.1.2 hz.1.2 hA, hz.2.2⟩)

/-- **`held_aemeasurable` in its exact words**, if value and crossing are unique for every marked cut. -/
theorem held_aemeasurable_exact {p : PairParameters} (hU : HeldUnique p) (hC : ChamberAna p) (hP : PocketAna p) (hX : CrossUniq) (j : Bool) (M : Measure Held)
    [SFinite M] (h : ∀ᵐ z ∂M, z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) :=
  held_aemeasurable_of hC hP j M (h.mono fun _ hz => ⟨hz.1, hz.2, fun _ hA => hX _ hz.1 j _ _ _ hA hz.2, hU _ hz.1 _ _ hz.2.1⟩)

/-- **`pair_aemeasurable` in its exact words** from `HeldUnique p` and the parts. -/
theorem pair_aemeasurable_exact {p : PairParameters} (hU : HeldUnique p) (hC : ChamberAna p) (hD : CorrAna p) (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2) (M.prod volume) :=
  pair_aemeasurable_of (fun I hI A hA => hU I hI A true hA) hC hD M h

end IGBlueprint.E3
