import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S31WindingData

/-! Copies from `IGBlueprint/S32OrderData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev SeedList := ℕ → ℂ
abbrev Tree := ℕ → Ray
abbrev LeafOrder := ℕ → ℕ → Prop

def distinctDense (z : SeedList) := DenseRange z ∧ Function.Injective z

def WholeTrees {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω)
    (z : SeedList) (h : Ω → PlaneField) (L R : Ω → Tree) :=
  distinctDense z ∧ planeSamples k (π/2) P z h L ∧ planeSamples k (-π/2) P z h R

def leftOrder (k : ℝ) (z : SeedList) (L : Tree) : LeafOrder :=
  fun i j => i ≠ j ∧ port k (π/2) z L i j = 0

def rightOrder (k : ℝ) (z : SeedList) (R : Tree) : LeafOrder :=
  fun i j => i ≠ j ∧ port k (-π/2) z R i j = 1

def strictDense (r : LeafOrder) :=
  (∀ i, ¬r i i) ∧ (∀ i j l, r i j → r j l → r i l) ∧
  (∀ i j, i ≠ j → r i j ∨ r j i) ∧ (∀ i j, r i j → ∃ l, r i l ∧ r l j) ∧
  ∀ i, ∃ j l, r j i ∧ r i l

end IGBlueprint

end

end
