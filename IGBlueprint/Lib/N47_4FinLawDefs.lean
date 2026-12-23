import IGBlueprint.Lib.N47_4FinDefs

/-!
# Node 47.4, `LawStep`: the first split

`Setup` collects the hypotheses of `LawStep`. The conditional law given the two walks is any kernel `κ`; at almost every pair of walks
* `FieldStep`: the fields in the cells are independent and have the laws of their words, for every valid choice of the charts;
* `DrawStep`: the piece of the radial path in a cell is the graph of the field in this cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint

/-- The hypotheses of `LawStep`. -/
structure Setup (K : ℝ) (w : Word) (u : ℂ) (Z : HField → BankPair) (B : Set Candidate) : Prop where
  hK : 8 ≤ K
  hw : w.branching K
  hu : u ∈ H
  cmp : comparisons K w u B
  dis : ∀ d ∈ B, disintegrates d K w u
  meas : AEMeasurable Z (w.field K)
  ae : ∀ᵐ g ∂w.field K, (Z g).bandLaw K (radialPath K w u g) ∧ (Z g).contacts ∩ disc = {pt 0} ∧
    ∀ V ∈ 𝓝 (pt 0), ∃ N ∈ 𝓝 (pt 0), ∀ d ∈ B, d.available K w g → d.tip K w u g ∈ N →
      ∀ s, Joined V (Z g s) (d.banks K w u g s)
  ahead : ∀ᵐ g ∂w.field K, ∀ V ∈ 𝓝 (pt 0), ∃ d ∈ B, d.available K w g ∧ Ahead d K w u g ∧ d.tip K w u g ∈ V

/-- Under the law `ν` the fields in the cells of `z` are independent and have the laws of their words. -/
structure FieldsAt (K : ℝ) (w : Word) (u : ℂ) (z : BankPair) (ν : Measure HField) : Prop where
  ex : ∀ C ∈ z.disks, ∃ c : RoundCell, c.valid K w u z C
  law : ∀ C ∈ z.disks, ∀ c : RoundCell, c.valid K w u z C → HasLawOn ν (c.field K u) ((c.b.innerWord K).field K)
  ind : ∀ c : Chamber → RoundCell, (∀ C ∈ z.disks, (c C).valid K w u z C) → iIndepFun (fun C : z.disks => (c C.val).field K u) ν

/-- **The fields in the cells, given the two walks.** -/
def FieldStep : Prop := Open35_3 → Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (Z : HField → BankPair) (B : Set Candidate), Setup K w u Z B →
  ∀ κ : BankPair → Measure HField, Given (w.field K) Z id κ → ∀ᵐ z ∂(w.field K).map Z, FieldsAt K w u z (κ z)

/-- **The pieces of the path in the cells are read from the fields**, given the two walks. -/
def DrawStep : Prop := Open35_3 → Open42_2 → ∀ (K : ℝ) (w : Word) (u : ℂ) (Z : HField → BankPair) (B : Set Candidate), Setup K w u Z B →
  ∀ κ : BankPair → Measure HField, Given (w.field K) Z id κ → ∀ᵐ z ∂(w.field K).map Z, ∀ C ∈ z.disks, ∀ c : RoundCell,
    c.valid K w u z C → ∀ᵐ g ∂κ z, drawn c K u C (radialPath K w u g) g

end IGBlueprint.Lib.N47_4Fin
