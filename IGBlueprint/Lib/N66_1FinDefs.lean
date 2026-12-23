import IGBlueprint.S64DiskData
import IGBlueprint.FusionCells
import IGBlueprint.CoverKernelsData
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N64_6FinDefs
import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N43_5FinDefs

/-!
# Node 66.1: the statement, and the steps

Below it the `radialTarget` reads `jointDisk`, so `geometricBanks` is taken from 56.9 (Lib), as in 57.2.

All fields are read in the common outward half-plane: `outF d K u g` is the outward field in the chart of a cell, and the field of the cell is its
signed form. `trc u Z` is the set of the points of the two banks in the outward half-plane.

The steps.
* `ShapeStep`, `MeasStep`: the glued banks `joined` are the geometric banks, and they are measurable.
* `LocalStep`: given the banks and a mean `T` the field is a free field around `T` off the banks (from 65.4, by the method of 25.1).
* `CellStep`: every disk of the banks has a valid cell.
* `ReadStep`: in every valid cell the field has the heights of the word off a countable closed set of real points.
* `FibreStep` (not random): a law of the field with these properties is the product law of the cells.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Fusion (block rootedPast)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint.Lib.N47_2Fin (Open35_3)
export IGBlueprint.Lib.N65_3Fin (Open64_5)
export IGBlueprint.Fusion (joined changed)
export IGBlueprint.Fusion (parentArm)

/-! ### The statement -/

section Rep

/-- **66.1**. -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    Conditional (w.field K) (geometricBanks K w u) id (fun Z J => ∃ d, coverFields K w u Z d J)

/-- **64.7**. -/
def Open64_7 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, rootedPast (fusedAt K w g u)

end Rep

/-- **What is used of 64.7**: the cover is injective on the disks and takes them off the banks. The clause on the rooted filling is not used. -/
def Core (d : Fusion) : Prop := InjOn (coverIn d.u) (joined d).occupied ∧ Disjoint (coverIn d.u '' (joined d).occupied) (coverIn d.u '' (joined d).rim)

def Core64_7 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K, Core (fusedAt K w g u)

theorem core_of (h : Open64_7) : Core64_7 := fun K w u hK hw hu => (h K w u hK hw hu).mono fun _ hg => ⟨hg.2.2.2.1, hg.2.2.2.2.1⟩

/-! ### The field in the outward half-plane -/

/-- The points of the two banks in the outward half-plane. -/
def trc (u : ℂ) (Z : BankPair) : Set ℂ := {z | pt z ∈ coverOut u '' Z.rim}

/-- The outward field in the chart of a cell. The field of the cell is its signed form. -/
def outF (d : RoundCell) (K : ℝ) (u : ℂ) (g : HField) : HField :=
  coordField hWin (localCoord ((d.projected u).chart u)) (d.projected u).arg (chi (dual K)) (centeredOut (dual K) g)

theorem coverField_out (d : RoundCell) (K : ℝ) (u : ℂ) (g : HField) : d.coverField K u g = signedIn (dual K) (outF d K u g) := rfl

/-- The field `h` has the values of the step data `b` near each real point off a countable closed set. -/
def Heights (b : Steps) (h : HField) : Prop :=
  ∃ F : Set ℝ, IsClosed F ∧ F.Countable ∧ ∀ x ∉ F, ∃ J : Set ℝ, IsOpen J ∧ x ∈ J ∧ boundaryValue h J (b.value x)

/-- **Given the banks and the mean `T` the outward field is a free field around `T` off the banks.** -/
structure Around (K : ℝ) (w : Word) (u : ℂ) (T : HField → HField) : Prop where
  green : GreenGiven (w.field K) (readSigma (w.field K) fun g => (geometricBanks K w u g, T g)) (centeredOut (dual K)) T
    (fun g => H \ trc u (geometricBanks K w u g))
  harm : ∀ᵐ g ∂w.field K, HarmonicDist (T g) (H \ trc u (geometricBanks K w u g))
  grows : ∀ᵐ g ∂w.field K, N43_5Fin.Grows (trc u (geometricBanks K w u g)) (T g)

/-! ### The steps -/

/-- The nodes which are used. Of 65.4 the statement and the two local descriptions of a bank are used. -/
structure Inputs : Prop where
  h35 : Open35_3
  h47 : N47_2Fin.Statement
  h57 : N57_2Fin.Statement
  h645 : Open64_5
  h646 : N64_6Fin.Statement
  h647 : Core64_7
  h654 : N65_4Fin.Statement
  ride : N65_4Fin.RideStep
  real : N65_4Fin.RealStep

/-- **The glued banks are the geometric banks.** -/
def ShapeStep : Prop := Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  properShape K w u g (joined (fusedAt K w g u))

/-- **The proper banks are unique** (not random). -/
def UniqueStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (g : HField) (Z Z' : BankPair), u ∈ H → properShape K w u g Z → properShape K w u g Z' → Z = Z'

/-- **The glued banks are measurable.** -/
def MeasStep : Prop := Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  AEMeasurable (fun g => joined (fusedAt K w g u)) (w.field K)

/-- **The field given the banks.** -/
def LocalStep : Prop := Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H →
  AEMeasurable (geometricBanks K w u) (w.field K) → (∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g)) → ∃ T, Around K w u T

/-- **Every disk has a valid cell.** -/
def CellStep : Prop := Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  properShape K w u g (joined (fusedAt K w g u)) → ∀ C ∈ (joined (fusedAt K w g u)).disks, ∃ d : RoundCell,
    d.coverValid K w u (joined (fusedAt K w g u)) C

/-- **The heights in the valid cells.** -/
def ReadStep : Prop := Inputs → ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → w.branching K → u ∈ H → ∀ᵐ g ∂w.field K,
  properShape K w u g (joined (fusedAt K w g u)) → ∀ C ∈ (joined (fusedAt K w g u)).disks, ∀ d : RoundCell,
    d.coverValid K w u (joined (fusedAt K w g u)) C → Heights d.b (outF d K u g)

/-- **The product law on a fibre of the banks** (one fixed law of the field). -/
def FibreStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ), narrow K → u ∈ H → ∀ (Z : BankPair) (X : Curve) (T : HField) (d : Chamber → RoundCell)
  (J : Measure HField), IsProbabilityMeasure J → Z.occupiedAt u X → HarmonicDist T (H \ trc u Z) → N43_5Fin.Grows (trc u Z) T →
    (∀ φ : HTest, ∫ g, cis (centeredOut (dual K) g φ) ∂J = charGaussian (T φ) (greenCov (H \ trc u Z) φ φ)) →
    (∀ C ∈ Z.disks, (d C).coverValid K w u Z C) → (∀ᵐ g ∂J, ∀ C ∈ Z.disks, Heights (d C).b (outF (d C) K u g)) →
      coverFields K w u Z d J

end IGBlueprint.Lib.N66_1Fin
