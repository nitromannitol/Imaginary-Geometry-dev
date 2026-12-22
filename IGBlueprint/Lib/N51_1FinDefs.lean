import IGBlueprint.S49SplitData
import IGBlueprint.FusionCells
import IGBlueprint.S51BoundaryData
import IGBlueprint.Lib.N49_2FinDefs
import IGBlueprint.Lib.N49_3FinDefs

/-!
# Node 51.1: the statement, and the steps

Two of the listed open inputs are used: `Open35_3` and `Stm49_2`. 47.2 is not needed, and 49.3 follows from `Open35_3` by
`N49_3Fin.n49_3`.

The steps. `J = w.field K`; `d_q` is the fusion of the branch to `q`; `X_q` its unsigned field; "read" means determined outside a null set.
* Geometry of the branches: `TreeStep`, `MarkStep`, `SameStep`, `BranchStep`, `PastStep`.
* Measurability: `CodeStep`, `TreeMeas`.
* Gaussian: `LawStep` (the law of `X_q` given the record and the field off the cell), `FarStep` (this record determines the other cells),
  `FieldStep` (the cuts and the fields in the cells determine the field).
* Rooted fillings: `BlockStep`, `RootStep`.
* Measure theory and area: `KernStep`, `AreaStep`, `ChartArea`, `SkelStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (boundaryTree boundaryDisks)
export IGBlueprint.BoundaryTree (decodes product)
export IGBlueprint (radialTarget interiorTarget interiorGraph)
export IGBlueprint (targetBranch)
export IGBlueprint.Lib.N36_2Fin (Open35_3)
export IGBlueprint (rootFill)
export IGBlueprint.Lib.N49_2Fin (Stm49_2)

/-! ### The statement -/

section Rep

/-- **51.1**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (e : BoundaryList) (_hK : narrow K) (_hw : w.branching K) (_he : e.good),
    boundaryDisks K w e ∧
    ∀ U a b f, StripChart f U a b →
      ∀ᵐ g ∂w.field K,
        volume (pt ⁻¹' (U ∩ f '' (boundaryTree K w e g).skeleton)) = 0

end Rep

/-! ### Geometry of the branches -/

section Geo

/-- **The cut to `q` is read from the boundary branches**, and its cell is a component of the complement of the skeleton. -/
def TreeStep : Prop := Open35_3 → ∀ K w e, narrow K → w.branching K → BoundaryList.good e →
  ∀ q ∈ H, ∀ᵐ g ∂w.field K, let d := fusedAt K w g q
    let T := boundaryTree K w e g
    pt q ∈ Fusion.cell d ∧ Fusion.cell d = T.face q ∧ (Fusion.past d).trace ⊆ T.skeleton ∧
      ∀ A, Curve.StrictPrefix A (Fusion.past d) → ∃ i, A.Prefix (T i)

/-- **The marked cell.** -/
def MarkStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ q ∈ H, ∀ᵐ g ∂w.field K, Fusion.marked (fusedAt K w g q)

/-- **Two targets in one cell** have the same cut and side, and their charts differ by a real affine map. -/
def SameStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ v ∈ H, ∀ᵐ g ∂w.field K,
  pt v ∈ Fusion.cell (fusedAt K w g u) → Fusion.sameAccess (fusedAt K w g u) (fusedAt K w g v)

/-- **The boundary branches determine the cut to `q`.** -/
def PastStep : Prop := Open35_3 → ∀ K w e, narrow K → w.branching K → BoundaryList.good e → ∀ q ∈ H,
  ∃ D : Set HField, (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, ∀ g' ∈ D, boundaryTree K w e g = boundaryTree K w e g' →
    Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q)

/-- **The cuts to a dense set of interior points determine each boundary branch.** -/
def BranchStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ x ∈ frontier half, ∀ z : ℕ → ℂ, denseList hWin z →
  ∃ D : Set HField, (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, ∀ g' ∈ D,
    (∀ i, Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g' (z i))) → targetBranch K w x g = targetBranch K w x g'

end Geo

/-! ### Measurability -/

section Meas

/-- **The cut determines its code**, in a measurable way. -/
def CodeStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ q ∈ H,
  Recovers (w.field K) (fun g => Fusion.past (fusedAt K w g q)) (fun g => Fusion.code (fusedAt K w g q))

/-- **The boundary branches are measurable.** -/
def TreeMeas : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ x ∈ frontier half,
  AEMeasurable (targetBranch K w x) (w.field K)

end Meas

/-! ### Gaussian steps -/

section Gauss

/-- The fields `g`, `g'` agree off the closure of `C`. -/
def OffEq (C : Region) (g g' : HField) : Prop := ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ H \ pt ⁻¹' closure C → g φ = g' φ

/-- **The law of the field in the cell**, given the cut and the field off the cell. The record `ζ` determines both. -/
def LawStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ q ∈ H,
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ζ : HField → Z) (σ : Z → Side) (D : Set HField), Measurable σ ∧
    Given (w.field K) ζ (fun g => Fusion.unsigned (fusedAt K w g q)) (fun z => (σ z).rootLaw K) ∧
    (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, σ (ζ g) = Fusion.side (fusedAt K w g q) ∧ ∀ g' ∈ D, ζ g = ζ g' →
      Fusion.past (fusedAt K w g q) = Fusion.past (fusedAt K w g' q) ∧ OffEq (Fusion.cell (fusedAt K w g q)) g g'

/-- **The cut to `u` and the field off its cell determine the cut to `v` and the field in its cell**, if `v` is not in the cell of `u`. -/
def FarStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ v ∈ H,
  ∃ D : Set HField, (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, ∀ g' ∈ D,
    Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g' u) → OffEq (Fusion.cell (fusedAt K w g u)) g g' →
      pt v ∉ Fusion.cell (fusedAt K w g u) → Fusion.past (fusedAt K w g v) = Fusion.past (fusedAt K w g' v) ∧
        Fusion.unsigned (fusedAt K w g v) = Fusion.unsigned (fusedAt K w g' v)

/-- **The cuts and the fields in the cells determine the field.** -/
def FieldStep : Prop := Open35_3 → ∀ K w, narrow K → w.branching K → ∀ z : ℕ → ℂ, inHalf z →
  ∃ D : Set HField, (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, ∀ g' ∈ D,
    (∀ i, Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g' (z i)) ∧
      Fusion.unsigned (fusedAt K w g (z i)) = Fusion.unsigned (fusedAt K w g' (z i))) → g = g'

end Gauss

/-! ### Rooted fillings -/

section Root

/-- **The rooted filling of a cell does not depend on the target.** -/
def BlockStep : Prop := Open35_3 → Stm49_2 → ∀ K w, narrow K → w.branching K → ∀ u ∈ H, ∀ v ∈ H, ∀ᵐ g ∂w.field K,
  pt v ∈ Fusion.cell (fusedAt K w g u) → Fusion.block (fusedAt K w g u) = Fusion.block (fusedAt K w g v)

/-- **The rooted filling of a cell determines the field in the cell.** -/
def RootStep : Prop := Open35_3 → Stm49_2 → ∀ K w, narrow K → w.branching K → ∀ q ∈ H,
  AEMeasurable (fun g => Fusion.block (fusedAt K w g q)) (w.field K) ∧
  ∃ D : Set HField, (∀ᵐ g ∂w.field K, g ∈ D) ∧ ∀ g ∈ D, ∀ g' ∈ D,
    Fusion.code (fusedAt K w g q) = Fusion.code (fusedAt K w g' q) → Fusion.block (fusedAt K w g q) = Fusion.block (fusedAt K w g' q) →
      Fusion.unsigned (fusedAt K w g q) = Fusion.unsigned (fusedAt K w g' q)

end Root

/-! ### Measure theory and area -/

section Area

/-- **A conditional product** from its one-step form: each `X i` has the law `κ (s i)` given a record `ζ i` which determines `B` and all
`X j` with `¬ E (B g) i j`. -/
def KernStep : Prop := ∀ {Ω T Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace T] [StandardBorelSpace T]
  [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → T) (X : ℕ → Ω → Y) (s : ℕ → T → Side)
  (κ : Side → Measure Y) (E : T → ℕ → ℕ → Prop), AEMeasurable B P → (∀ i, AEMeasurable (X i) P) → (∀ i, Measurable (s i)) →
    (∀ a, IsProbabilityMeasure (κ a)) → (∀ i j, ∃ M : Set T, MeasurableSet M ∧ ∀ᵐ x ∂P, B x ∈ M ↔ E (B x) i j) →
    (∀ i, ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z) (ζ : Ω → Z) (σ : Z → Side) (D : Set Ω), Measurable σ ∧
      Given P ζ (X i) (fun z => κ (σ z)) ∧ (∀ᵐ x ∂P, x ∈ D) ∧ ∀ x ∈ D, σ (ζ x) = s i (B x) ∧ ∀ y ∈ D, ζ x = ζ y →
        B x = B y ∧ ∀ j, ¬ E (B x) i j → X j x = X j y) →
    ∀ Q : T → Ω → Prop, (∀ᵐ x ∂P, Q (B x) x) →
      Conditional P B id fun t M => (∀ᵐ x ∂M, Q t x) ∧ (∀ i, HasLawOn M (X i) (κ (s i t))) ∧
        ∀ (n : ℕ) (l : Fin n → ℕ), (∀ i j, i ≠ j → ¬ E t (l i) (l j)) → iIndepFun (X ∘ l) M

/-- **The skeleton has no area** (theorem of Fubini). -/
def AreaStep : Prop := ∀ (P : Measure HField) [IsProbabilityMeasure P] (T : HField → BoundaryTree), AEMeasurable T P →
  (∀ q ∈ H, ∀ᵐ g ∂P, pt q ∉ (T g).skeleton) → ∀ᵐ g ∂P, volume (H ∩ pt ⁻¹' (T g).skeleton) = 0

/-- **Charts keep null sets.** -/
def ChartArea : Prop := ∀ (S : Region) U a b f, S ⊆ closure half → StripChart f U a b → volume (H ∩ pt ⁻¹' S) = 0 →
  volume (pt ⁻¹' (U ∩ f '' S)) = 0

/-- **The cells determine the skeleton** (deterministic). -/
def SkelStep : Prop := ∀ (T T' : BoundaryTree) (z : ℕ → ℂ), denseList hWin z → (∀ i, (T i).trace ⊆ closure half) →
  (∀ i, (T' i).trace ⊆ closure half) → (∀ i, pt (z i) ∉ T.skeleton ∧ pt (z i) ∉ T'.skeleton ∧ T.face (z i) = T'.face (z i)) →
    T.skeleton = T'.skeleton

end Area

end IGBlueprint.Lib.N51_1Fin
