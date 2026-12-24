import IGBlueprint.Lib.N79_1RulPts
import IGBlueprint.Lib.N79_1CrossMeas

/-!
# Step 1b of 79.1, `OrderStep`: the parts

`full p s j A`: the lift number `j` of the line `s` through the curve `A`, on the whole time axis, with normalized secants and with the reading
which its own angle prescribes. `next s`: the lift of the other line which is the next one above lift `0` of line `s`.
The upper line of such a pair has the smaller offset (gaps `d` and `r - d`).

* `MeetStep`: in the open strip two neighbours obey the local rule of 27.5 at every contact, with these absolute readings.
* `BaseStep`: at a contact on the inner edge the upper line does not go below the lower one.
* `MarkStep`: no visit of the marks, no visit of `[force - 2π, force]` by the first line, no arc on the inner edge.
* `ApartStep`: the two lines do not land at the same point.

The assembly is `orderStep_of` in `N79_1RulOrdAsm`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulOrd

open IGBlueprint
open IGBlueprint.Lib.N29_1 (upSet downSet)

/-- Lift `j` of line `s` through `A`: the line of angle `pathAngle p s`, one turn up lowers the reading by `r`. -/
def full (p : PairParameters) (s : Bool) (j : ℤ) (A : Curve) : Passage :=
  ⟨univ, deck j ∘ N79_1Cross.ext A, logSecants univ (N79_1Cross.ext A), -(if s then p.d else 0) - j * p.r⟩

/-- The lift of line `!s` just above lift `0` of line `s`. -/
def next (s : Bool) : ℤ := if s then 1 else 0

/-- The local rule for two lines at a contact, without the reference pair of `LocalRule`. -/
def Contact (k : ℝ) (x y : Passage) (s t : ℝ) : Prop :=
  (x.sameIn y s t → x.matchedIn y k s t) ∧ (¬ x.sameIn y s t → x.rule y k s t) ∧
    ¬ ∃ u v, s < u ∧ v < t ∧ x.piece s u = y.piece t v

/-- `T` holds for every good situation; no test of `matched`, no held line. -/
def InGood (T : (p : PairParameters) → AnnularCut → Prop) : Prop :=
  ∀ p : PairParameters, p.good → (∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) →
    ∀ I : AnnularCut, I.marked → I.separated → T p I

/-- Contacts in the open strip. -/
def MeetStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A B : Curve),
  I.graphAt p h s A → I.graphAt p h (!s) B → ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
    let x := full p s 0 A
    let y := full p (!s) (next s) B
    x.pos u = y.pos v → (x.pos u).re ∈ Ioo 0 I.modulus → Contact p.q x y u v

/-- Contacts on the inner edge, off the starts. -/
def BaseStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A B : Curve),
  I.graphAt p h s A → I.graphAt p h (!s) B → ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
    let x := full p s 0 A
    let y := full p (!s) (next s) B
    x.pos u = y.pos v → (x.pos u).re = 0 → (∀ w ≤ v, y.pos w ∈ closure (upSet x.pos)) →
      ¬ ∃ᶠ w in 𝓝[>] v, y.pos w ∈ downSet x.pos

/-- One line and the inner edge. -/
def MarkStep : Prop := InGood fun p I => ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (A : Curve), I.graphAt p h s A →
  (∀ (j : ℤ) (e : Bool), pt (deck j (value (I.start e))) ∉ A.openTrace) ∧
  (s = false → Disjoint (A.trace \ {A.start}) (pt '' ((fun y : ℝ => y*Complex.I) '' Icc (I.force-fullTurn) I.force))) ∧
  ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ r ∈ Ioo u v, A.run r ∉ I.base

/-- The moving line does not land where the held one did. -/
def ApartStep : Prop := N79_1Rul.InAll fun p I second => ∀ᵐ h ∂N79_1Rul.onHeld p I second,
  let x := I.experiment p h
  (N79_1Rul.moved second x).finish ∈ I.oneEdge →
    ∀ j : ℤ, value (N79_1Rul.moved second x).finish ≠ deck j (value (N79_1Rul.held second x).finish)

end IGBlueprint.Lib.N79_1RulOrd
