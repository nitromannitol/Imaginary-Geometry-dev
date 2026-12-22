import IGBlueprint.Lib.N7_4FinLMD
import IGBlueprint.Lib.N7_4FinYCJ
import IGBlueprint.Lib.N7_4FinO
import IGBlueprint.S04Local

/-!
# Node 7.4: the pair laws from the restart and the agreement of the orders

`hasPair_of`: `HasPair` from the restart of the first line (`MCut`) and the agreement of the two orders (`Agr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib

variable {k : ℝ}

theorem local41 (hk : ordinary k) : N5_2Fin.Local41 k := (IGBlueprint.n4_1 k hk.1).1

theorem ycut (hk : ordinary k) : YCut k := by
  unfold YCut
  intros
  apply y_cut hk (local41 hk) <;> assumption

/-- **The pair laws**, from the restart of the first line and the agreement of the two orders. -/
theorem hasPair_of (hk : ordinary k) (hm : MCut k)
    (hA : ∀ (s : Side) (w : Word) (J : Measure (Curve × Curve)) (J₂ : Curve → Measure Curve), IsFiniteMeasure J →
      St k s w 0 → FstLaw k s w 0 J → ExtF k s w 0 J₂ → Agr k s w J J₂) (s : Side) : HasPair k s := by
  intro w e hw hcan he ho hlow
  rcases he.lt_or_eq with h | h
  · exact ⟨_, pair_law hk (local41 hk) hw hcan h ho hlow⟩
  · obtain rfl : e = 0 := (mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne s)
    have hst : St k s w 0 := ⟨hw, hcan, hlow, ho⟩
    exact zero_law hk (local41 hk) (ycut hk) hm hst fun J J₂ hJ h1 h2 => hA s w J J₂ hJ hst h1 h2

end IGBlueprint.Lib.N7_4Fin
