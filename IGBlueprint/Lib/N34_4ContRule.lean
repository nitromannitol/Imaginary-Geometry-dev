import IGBlueprint.Lib.N28_4TwoSeedDefs
import IGBlueprint.Lib.N28_4NoSplit
import IGBlueprint.S34CellsData

/-! # Node 34.4: the contact rule of the two samples, from the rule of two seeds

`cont_of_contact` of the line-merging sub-root, with the rule of two seeds at equal angles as the
only input: a meeting with a common incoming piece has a matched, hence common, outgoing piece. -/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N28_4

variable {Ω : Type} [MeasurableSpace Ω]

theorem cont_of_contact (k θ : ℝ) (hT : TwoSeedRule k θ θ) (hk : 8/3 < k) (hu : k < 4)
    (P : Measure Ω) (z w : ℂ) (hzw : w ≠ z) (h : Ω → PlaneField) (X Y : Ω → Ray)
    (hp : IsProbabilityMeasure P)
    (hX : ordinarySample P (.plane (period k)) k w θ h X)
    (hY : ordinarySample P (.plane (period k)) k z θ h Y) :
    ∀ᵐ x ∂P, Tame (Passage.ray ⊤ w (X x) k θ) ∧ Tame (Passage.ray ⊤ z (Y x) k θ) ∧
      ContRule (Passage.ray ⊤ w (X x) k θ) (Passage.ray ⊤ z (Y x) k θ) := by
  refine (hT (.plane (period k)) P h hX.1 rfl hp hX.2.1 w z X Y hzw hX.2.2 hY.2.2).mono ?_
  rintro x ⟨ha, hb, hm⟩
  refine ⟨ha, hb, fun s t hpair hin => ?_⟩
  obtain ⟨A, B, hA, hB, eA, eB, -, hrule, -⟩ := hm s t hpair.2.2
  have pA : ∀ s u, A.piece s u = (Passage.ray ⊤ w (X x) k θ).piece s u := fun s u => by
    unfold Passage.piece; rw [eA]
  have pB : ∀ s u, B.piece s u = (Passage.ray ⊤ z (Y x) k θ).piece s u := fun s u => by
    unfold Passage.piece; rw [eB]
  have hin' : A.sameIn B s t := by
    obtain ⟨u, -, v, -, hus, hvt, he⟩ := hin
    exact ⟨u, by rw [hA.all]; exact mem_univ _, v, by rw [hB.all]; exact mem_univ _, hus, hvt,
      by rw [pA, pB]; exact he⟩
  obtain ⟨u, -, v, -, hsu, htv, he, -⟩ := (hrule hin').2
  exact ⟨u, by rw [ha.all]; exact mem_univ _, v, by rw [hb.all]; exact mem_univ _, hsu, htv,
    by rw [← pA, ← pB]; exact he⟩

end IGBlueprint.Lib.N34_4

end
