import IGBlueprint.Lib.N78_1FinWrdB

/-!
# 78.1, `boundary_steps`: the text and its parts

The boundary of the region of two observed lines is a circle of angles. `Reads S`: on the set `S` of angles the boundary runs along one line, in one
direction of time. `SideReads`: this holds on both sides of every angle. By compactness there are then finitely many changes (`N78_BdsAsm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The outer datum of two lines is a finite step function: finitely many breaks, continuous from the right at 0 and at
each of them. -/
def Stepped (p : PairParameters) (e : Exp) (m : Curve × Curve) : Prop :=
  (Datum.breaks p e m).Finite ∧ ∀ b ∈ insert (0 : ℝ) (Datum.breaks p e m),
    ∃ ε > 0, ∀ y ∈ Ioo b (b + ε), Datum.heightFrom p e m y = Datum.heightFrom p e m b

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Bds

open IGBlueprint IGBlueprint.E3

/-- The two observed lines. -/
def two (e : Exp) (x : DirectedPair) (γ : Ray × Ray) : Curve × Curve := (line e x γ false, line e x γ true)

/-- On the angles `S` the boundary runs along one line, in one direction of time. -/
def Reads (e : Exp) (m : Curve × Curve) (S : Set ℝ) : Prop :=
  ∃ j : Bool, ∃ τ : ℝ → ℝ, ContinuousOn τ S ∧ (StrictMonoOn τ S ∨ StrictAntiOn τ S) ∧
    ∀ y ∈ S, τ y ∈ Ico (0 : ℝ) 1 ∧ (Datum.lineOf m j).run (τ y) = Datum.edge e m y

/-- Both sides of the angle `x`. -/
def SideReads (e : Exp) (m : Curve × Curve) (x : ℝ) : Prop :=
  ∃ ε > 0, Reads e m (Ioo (x - ε) x) ∧ Reads e m (Ioo x (x + ε))

/-- A line does not retrace itself nor the other one. -/
def Once (m : Curve × Curve) : Prop :=
  ∀ j : Bool, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t ∈ Ioo a b,
    (Datum.lineOf m j).times ((Datum.lineOf m j).run t) = {t} ∧
      (Datum.lineOf m j).run t ∉ (Datum.lineOf m (!j)).trace

/-- The logarithms of `Datum` are what they should be. -/
def Logs (e : Exp) (m : Curve × Curve) : Prop :=
  Datum.IsLogChart e m (Datum.logChart e m) ∧ ∀ j, Datum.IsLineLift e m j (Datum.lineLift e m j)

end IGBlueprint.Lib.N78_Bds
