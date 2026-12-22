import IGBlueprint.S31InverseData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The abstract finite-tree order can be read at the merger
on the bordering log lift. The sense of the two orders is opposite. -/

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

def orderCode (r : LeafOrder) := fun i j => decide (r i j)

def strictDense (r : LeafOrder) :=
  (∀ i, ¬r i i) ∧ (∀ i j l, r i j → r j l → r i l) ∧
  (∀ i j, i ≠ j → r i j ∨ r j i) ∧ (∀ i j, r i j → ∃ l, r i l ∧ r l j) ∧
  ∀ i, ∃ j l, r j i ∧ r i l

def boundedIntervals (r : LeafOrder) (z : SeedList) :=
  (∀ i j, r i j → Bornology.IsBounded (z '' {l | r i l ∧ r l j})) ∧
  ∀ o : ℂ, ∀ t : ℝ, 0 < t → ∃ i j, r i j ∧
    ∀ l, z l ∈ Metric.ball o t → r i l ∧ r l j

def orderedCells (k : ℝ) (z : SeedList) (L R : Tree) :=
  let r := leftOrder k z L
  strictDense r ∧ boundedIntervals r z ∧ r = rightOrder k z R ∧
  (∀ i j, i ≠ j → (∃! e, attachesTo k (π/2) z L i j e) ∧
      (∃! e, attachesTo k (-π/2) z R i j e)) ∧
  ∀ i j l, r i j → i ≠ l → j ≠ l →
    let c := walkAround z L R i j
    z l ∉ c.finiteTrace ∧ c.winds (z l) (if r i l ∧ r l j then -1 else 0)

end IGBlueprint
