import IGBlueprint.Lib.N72_6FinFst
import IGBlueprint.Lib.N72_6FinTwo
import IGBlueprint.Lib.N66_1FinDefs
import IGBlueprint.Lib.N49_5FinPrA
import IGBlueprint.Lib.N31_1FinN2Ch

/-!
# Node 72.6: the parts of the second half

The first half is proved (`first_of_inputs`). The second half is the law of the field and of the path in the disks, given the banks. All fields are read in the
common outward half-plane: `outC p d x` is the outward field in the chart of the cell `d`, and `cellField p d x` is its signed form. `ctr Z`: the points of the
two banks, projected to the disc.

* `MeasStep`: the banks are measurable.
* `LocalStep`: given the banks and a mean `T`, the field in the disc is a free field around `T` off the projected banks.
* `CellStep`: every disk of the banks has a cell.
* `ReadStep`: in every cell the field has the heights of the word of the cell, off a countable closed set of real points.
* `FibreStep` (not random): a law with these properties is the product law of the cells.
* `GraphStep`: given the banks, the piece in a disk is the graph path of the field of its cell.
* `CritStep`: a disk after the joining one has no interval of the circle on its boundary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N66_1Fin (Heights)

/-- The points of the two banks, projected to the plane of the disc. -/
def ctr (Z : BankPair) : Set ℂ := {z | pt z ∈ coneProjection '' Z.rim}

/-- The outward field in the chart of a cell. The field of the cell is its signed form. -/
def outC (p : ConeProfile) (d : RoundCell) (x : DiskPair) : HField := centeredOut (dual p.K) (cellField p d x)

/-- **A cell of the disk `C`**: `RoundCell.coverValid` with `cellGenuine` for the traced intervals and `coverHeight` for their heights. -/
structure Cell (p : ConeProfile) (Z : BankPair) (C : Chamber) (d : RoundCell) : Prop where
  fits : Z.fits C d.f
  ground : d.grounded Z
  valid : d.b.valid
  legal : (d.b.innerWord p.K).legal
  cum : ∀ s r, 0 ≤ r → (d.b.innerWord p.K).cum s r ≤ crit p.K
  ends : frontier (ConeProfile.cellGenuine d) ⊆ (d.b.changes : Set ℝ)
  marks : ∀ y ∈ ConeProfile.cellGenuine d, ∀ t : ℝ, d.f (realPt y) = realPt t → p.realMark t → y ∈ d.b.changes
  /-- `RoundCell.arg` at a real point is a limit in the plane, so this has to be asked: the argument has its boundary values on the traced intervals. -/
  rim : ∀ y ∈ ConeProfile.cellGenuine d, ∀ t : ℝ, d.f (realPt y) = realPt t → Tendsto d.arg (𝓝[H] (y : ℂ)) (𝓝 (d.arg y))
  genuine : ∀ y ∈ ConeProfile.cellGenuine d, ∀ t : ℝ, d.f (realPt y) = realPt t → ¬p.realMark t →
    d.b.value y = p.coverHeight t - chi (dual p.K) * d.arg y
  gap : ∀ s : Side, ∀ y ∈ s.ray, y ∉ d.b.changes → y ∉ ConeProfile.cellGenuine d →
    d.b.value y = -s.sign * lam p.K ∧ (d.b.innerWord p.K).cum s.opp |y⁻¹| = crit p.K
  critical : ConeProfile.cellGenuine d = ∅ → criticalDisk p.K d

/-- **Given the banks and the mean `T` the field is a free field around `T` off the projected banks.** -/
structure Around (p : ConeProfile) (T : DiskPair → DiskField) : Prop where
  green : GreenGiven (markedLaw p) (readSigma (markedLaw p) fun x => (banks p x, T x)) (fun x => x.2) T (fun x => D \ ctr (banks p x))
  harm : ∀ᵐ x ∂markedLaw p, HarmonicDist (T x) (D \ ctr (banks p x))
  grows : ∀ᵐ x ∂markedLaw p, logBound (hvalue (T x)) D (ctr (banks p x) ∪ circle)

/-! ### The parts -/

/-- **The banks are measurable.** -/
def MeasStep : Prop := ∀ p, Fit p → AEMeasurable (banks p) (markedLaw p)

/-- **The field given the banks.** -/
def LocalStep : Prop := ∀ p, Fit p → AEMeasurable (banks p) (markedLaw p) → ∃ T, Around p T

/-- **Every disk of the banks has a cell.** -/
def CellStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∃ d, Cell p (banks p x) C d

/-- **The heights in the cells.** -/
def ReadStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, ∀ C ∈ (banks p x).disks, ∀ d, Cell p (banks p x) C d → Heights d.b (outC p d x)

/-- The fields of the cells are independent and have the laws of the words. -/
def FieldLaw (p : ConeProfile) (Z : BankPair) (d : Chamber → RoundCell) (J : Measure DiskPair) : Prop :=
  (∀ C ∈ Z.disks, HasLawOn J (cellField p (d C)) (((d C).b.innerWord p.K).field p.K)) ∧
    iIndepFun (fun C : Z.disks => cellField p (d C.1)) J

/-- **The product law on a fibre of the banks** (one fixed law; not random). -/
def FibreStep : Prop := ∀ p, Fit p → ∀ (x₀ : DiskPair) (Z : BankPair) (T : DiskField) (d : Chamber → RoundCell) (J : Measure DiskPair),
  IsProbabilityMeasure J → shape p x₀ Z → HarmonicDist T (D \ ctr Z) → logBound (hvalue T) D (ctr Z ∪ circle) →
    (∀ φ : DiskTest, ∫ x, cis (x.2 φ) ∂J = charGaussian (T φ) (greenCov (D \ ctr Z) φ φ)) →
    (∀ C ∈ Z.disks, Cell p Z C (d C)) → (∀ᵐ x ∂J, ∀ C ∈ Z.disks, Heights (d C).b (outC p (d C) x)) → FieldLaw p Z d J

/-- **Given the banks, the piece in a disk is the graph path of the field of its cell.** -/
def GraphStep : Prop := ∀ p, Fit p → (∃ T, Around p T) → ∀ κ, Given (markedLaw p) (banks p) id κ → ∀ᵐ Z ∂(markedLaw p).map (banks p),
  ∀ C ∈ Z.disks, ∀ d, Cell p Z C d → HasLawOn (κ Z) (cellField p d) ((d.b.innerWord p.K).field p.K) →
    ∀ᵐ x ∂κ Z, C.piece (p.lift x) = (graphPath p.K (d.b.innerWord p.K) (cellField p d x)).map (d.f ∘ exchange)

/-- **A disk after the joining one has no traced interval.** -/
def CritStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, ∀ B, joinsAt p x B → ∀ C ∈ (banks p x).disks, B.prior C (p.lift x) →
  ∀ f : RoundCell, (banks p x).fits C f.f → ConeProfile.cellGenuine f = ∅

end IGBlueprint.Lib.N72_6Fin
