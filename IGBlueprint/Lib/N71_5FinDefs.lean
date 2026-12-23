import IGBlueprint.Lib.N44_3FinDefs

/-!
# Node 71.5: the statement in the wording of the shared main, and the steps

Below it `flipField` differs (through `matchingPair` and `highFill`), so `matchingPair` and `betweenArms` are those of `N44_3FinDefs`, with
the mirrored field.

Steps, each of which stands alone:
* `MeetStep` (deterministic): two arms of one colour which meet have the same end;
* `ApartStep` (deterministic): among the arms of one colour from a dense list, two are disjoint, since their ends are dense in a shore;
* `ArmStep`: the clause on the arms at one point;
* `ShapeStep`: almost surely the arms from a dense list have the shape `Legs`;
* `CountStep` (measure theory): from an almost sure pair to a fixed pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_5Fin

export IGBlueprint.Lib.N44_3Fin (matchingPair)
export IGBlueprint (betweenArms)

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

/-- **Node 71.5** in the wording of the shared main. -/
def Statement : Prop :=
  ∀ (z : SeedList) (_hz : inHalf z),
    let w := Word.bare
    let P := w.field 8
    (∀ u ∈ H, ∀ᵐ g ∂P, betweenArms 8 w u g) ∧
    ∀ s : Side,
      let A := fun g i => let p := matchingPair 8 w (z i) g
                          (s.select p.1 p.2).path
      (∀ᵐ g ∂P, ∃ i j, i ≠ j ∧ Disjoint (A g i).trace (A g j).trace) ∧
      ∃ i j, i ≠ j ∧ 0 < P {g | Disjoint (A g i).trace (A g j).trace}

/-! ### The steps -/

/-- **Two arms of one colour which meet have the same end.** -/
def MeetStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve), N44_1Fin.Legs z a → ∀ (s : Side) (i j : ℕ),
  ¬Disjoint (a s i).trace (a s j).trace → (a s i).finish = (a s j).finish

/-- **Two arms of one colour are disjoint.** -/
def ApartStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve), N44_1Fin.Legs z a → ∀ s : Side,
  ∃ i j, i ≠ j ∧ Disjoint (a s i).trace (a s j).trace

/-- **The clause on the arms** for the bare word at eight. -/
def ArmStep : Prop := N43_3Fin.Statement flip → N43_4Fin.Statement → ∀ u ∈ H, ∀ᵐ g ∂Word.bare.field 8, betweenArms 8 .bare u g

/-- **The shape of the arms** for the bare word at eight. -/
def ShapeStep : Prop := N43_3Fin.Statement flip → N43_4Fin.Statement → ∀ z : SeedList, inHalf z →
  ∀ᵐ g ∂Word.bare.field 8, N44_1Fin.Legs z (N44_1Fin.legs 8 .bare z g)

/-- **From an almost sure pair to a fixed pair.** No measurability is needed. -/
def CountStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → ℕ → Set Ω),
  (∀ᵐ x ∂P, ∃ i j, i ≠ j ∧ x ∈ E i j) → ∃ i j, i ≠ j ∧ 0 < P (E i j)

structure All : Prop where
  meet : MeetStep
  apart : ApartStep
  arm : ArmStep
  shape : ShapeStep
  count : @CountStep

/-- **Node 71.5 from the steps**, 43.3 and 43.4. -/
theorem of_steps (S : All) (h43 : N43_3Fin.Statement flip) (h44 : N43_4Fin.Statement) : Statement := by
  intro z hz
  have : IsProbabilityMeasure (Word.bare.field 8) := N7_1F.isProb_word 8 .bare
  refine ⟨S.arm h43 h44, fun s => ?_⟩
  have key : ∀ᵐ g ∂Word.bare.field 8, ∃ i j, i ≠ j ∧ Disjoint (N44_1Fin.legs 8 .bare z g s i).trace (N44_1Fin.legs 8 .bare z g s j).trace := by
    filter_upwards [S.shape h43 h44 z hz] with g L
    exact S.apart z _ L s
  cases s
  · exact ⟨key, S.count _ (fun i j => {g | Disjoint (N44_1Fin.legs 8 .bare z g .left i).trace (N44_1Fin.legs 8 .bare z g .left j).trace}) key⟩
  · exact ⟨key, S.count _ (fun i j => {g | Disjoint (N44_1Fin.legs 8 .bare z g .right i).trace (N44_1Fin.legs 8 .bare z g .right j).trace}) key⟩

end IGBlueprint.Lib.N71_5Fin
