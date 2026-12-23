import IGBlueprint.Lib.N72_6FinReaAsm
import IGBlueprint.Lib.N72_7FinDefs

/-!
# Node 72.6: `ReadStep` without walks before the seam, the parts

`ClearAt` asks for one walk which sees BOTH sides of the bank. Before the seam (`N72_7Fin.seam`: the foot, the start of the lap) the bank touches the old lap in uncountably many
points, and there such a walk must see through the lap. The heights in the cells need only the side of the cell. That side lies in the domain at the collision, and there the
walls are the lines of a plane field (72.4: `Frd`, `Rfs`, `seen_one`), which has its heights at every point of a line (`N66_1Fin.Seat`, `ray_seat`).

* `Fg`: the chart and the turn of a cell, without the data. `Rd m`: at the time `t` the bank gives the cells the value of its side, moved by `m`.
* `ShiftStep`: before the seam this holds with ONE constant `m` for both banks. (The plane field is known up to a multiple of `r` only.)
* `AnchorStep`: the value of the side itself, without a constant, at uncountably many times of one bank before the seam.
* `MirRead`: the reflection keeps `Rd 0` (not random).
`ShiftStep` and `AnchorStep` are asked at the increasing collision only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T)
open IGBlueprint.Lib.N72_5Fin (Reflects)

/-- The chart and the turn of a cell of the disk `C`. -/
structure Fg (Z : BankPair) (C : Chamber) (d : RoundCell) : Prop where
  fits : Z.fits C d.f
  ground : d.grounded Z

/-- **The value which the bank of the side `s` gives at the time `t`** to the cells: over the half-plane the value of the side, moved by `m`; at a contact which is not
traced some value. -/
def Rd (m : ℝ) (p : ConeProfile) (x : DiskPair) (Z : BankPair) (s : Side) (t : ℝ) : Prop :=
  ∀ C ∈ Z.disks, ∀ d : RoundCell, Fg Z C d → ∀ y ∈ s.ray, (Z s).run t = d.f (realPt y) →
    (d.f (realPt y) ∈ half → ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K + m)) ∧
    (d.f (realPt y) ∉ half → y ∉ ConeProfile.cellGenuine d → ∃ v, ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) v)

/-- `Rd 0` off countably many times of `(a, b)`. -/
def RdOn (p : ConeProfile) (x : DiskPair) (Z : BankPair) (s : Side) (a b : ℝ) : Prop :=
  ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo a b, t ∉ E → Rd 0 p x Z s t

/-- The value of the side itself is seen in one cell at the time `t`. -/
def Anch (p : ConeProfile) (x : DiskPair) (Z : BankPair) (s : Side) (t : ℝ) : Prop :=
  ∃ C ∈ Z.disks, ∃ d : RoundCell, Fg Z C d ∧ ∃ y ∈ s.ray, (Z s).run t = d.f (realPt y) ∧ d.f (realPt y) ∈ half ∧
    ∃ q > 0, boundaryValue (outC p d x) (Ioo (y - q) (y + q)) (-s.sign * lam p.K)

/-- **Before the seam the heights are right up to one constant.** -/
def ShiftStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
  ∀ d : IGBlueprint.ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → ∃ m : ℝ, ∀ s, ∀ c ∈ Ioo (0 : ℝ) 1,
    (banks p x s).run c = s.select d.lap.start (d.embed (realPt d.foot)) → ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ Ioo 0 c, t ∉ E → Rd m p x (banks p x) s t

/-- **Before the seam the heights are right at many times.** -/
def AnchorStep : Prop := ∀ p, Fit p → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → shape p x (banks p x) →
  ∀ d : IGBlueprint.ConeCollision, d.record p x → glued d p x → N72_3Fin.Rec4.Rt p d → ∃ s, ∃ c ∈ Ioo (0 : ℝ) 1,
    (banks p x s).run c = s.select d.lap.start (d.embed (realPt d.foot)) ∧ ¬ {t ∈ Ioo 0 c | Anch p x (banks p x) s t}.Countable

/-- **The reflection keeps the values** (not random). -/
def MirRead : Prop := ∀ p, Fit p → ∀ (x : DiskPair) (g : DiskField), Reflects p x g → ∀ Z : BankPair, shape p x Z →
  shape (N72_3Fin.reflected p) (N72_3Fin.reverseDriver p x.1, g) (N72_3Fin.flipB Z) → ∀ (s : Side) (t : ℝ),
    Rd 0 (N72_3Fin.reflected p) (N72_3Fin.reverseDriver p x.1, g) (N72_3Fin.flipB Z) s.opp t → Rd 0 p x Z s t

end IGBlueprint.Lib.N72_6Fin
