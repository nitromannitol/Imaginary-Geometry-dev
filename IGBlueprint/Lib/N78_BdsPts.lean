import IGBlueprint.Lib.N78_BdsDefs

/-!
# 78.1, `boundary_steps`: the four open parts

* `AuxReads` (almost surely): at an auxiliary the boundary is read along the two banks of the ray. From `banksAt` for exit rays (29.6).
* `TailReads` (for each pair): at the tail of a path the boundary is read along the two walls of one cell between two ordered lifts.
* `TimesOnce` (almost surely): a line does not retrace itself nor the other one.
* `MidSeen` (for each pair): the middle of each receiver arc is seen; a clause of `receiver_arc`.

`Good y`: both sides of the angle `y` are read, and if the point lies on a free arc `e.arc j`, a whole neighbourhood of `y` is read (there the boundary does not turn).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3

/-- Both sides of `y` are read; at a point of a free arc a whole neighbourhood is read. -/
def Good (e : Exp) (m : Curve × Curve) (y : ℝ) : Prop :=
  SideReads e m y ∧ ((∃ j, Datum.edge e m y ∈ (Datum.lineOf m j).run '' e.arc j) → ∃ ε > 0, Reads e m (Ioo (y - ε) (y + ε)))

/-- **Part 1, the ray fact**: the boundary at an auxiliary, off its end. -/
def AuxReads : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ (e : Exp) (S : Source p P e),
  ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → ∀ (j : Bool) (y : ℝ),
    Datum.edge e (two e (S.X ω) (S.Γ ω)) y ∈ (aux e (S.X ω) (S.Γ ω) j).trace \ {(aux e (S.X ω) (S.Γ ω) j).finish} →
      Good e (two e (S.X ω) (S.Γ ω)) y

/-- **Part 2, the paths**: the boundary at the tail of a path, off its beginning. The pole is a point of the tail. -/
def TailReads : Prop := ∀ (e : Exp) (x : DirectedPair) (γ : Ray × Ray), Base e x γ → ∀ (j : Bool) (y : ℝ),
  Datum.edge e (two e x γ) y ∈ ((pr x j).part (arrive e x γ j) 1).trace \ {(aux e x γ j).finish} → Good e (two e x γ) y

/-- **Part 3**: in each interval of time a line has a point which it visits once and which is not on the other line. -/
def TimesOnce : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ (e : Exp) (S : Source p P e),
  ∀ᵐ ω ∂ S.μ, Base e (S.X ω) (S.Γ ω) → Once (two e (S.X ω) (S.Γ ω))

/-- **Part 4**: the middle of the free arc is seen at an angle of the receiver. It follows from `receiver_arc` of the other group. -/
def MidSeen : Prop := ∀ (e : Exp) (x : DirectedPair) (γ : Ray × Ray), Base e x γ → ∀ j : Bool,
  ∃ y ∈ Datum.receiverSet e (two e x γ) j, Datum.edge e (two e x γ) y = (Datum.lineOf (two e x γ) j).run (Datum.midTime e j)

end IGBlueprint.Lib.N78_Bds
