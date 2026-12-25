import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S28GraphData
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S22Data
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Seeds
import IGBlueprintAudit.Common.LQGMetric.Statement.Field
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.GFF.Defs
import IGBlueprintAudit.IV1_2.Defs.QuantumZipper.Statements.Thm11
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Fields
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_2.Defs.LQGMetric.Field.ZeroBoundary
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Radial
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Chordal
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_2.Defs.InteractingSLE.Frozen.Spec.sleLambda
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.DiskMean
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Couplings
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Windows
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Marks
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S21Radial
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.CompactExits
import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.S21Entrance
import Mathlib

/-! # Imaginary Geometry IV, Theorem 1.2: the path is a function of the field.

This file and the files under `Defs/` and `../Common/` import Mathlib only. Each of those holds the declarations which the statement uses
from one file of the library, under their own names, and imports the same parts of Mathlib as that file. The comparator checks that each of them is identical to the
one the proof is checked against. The theorem is at the end.
-/

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_2

/-- The chosen laws and the entrance coupling, for which no domain is needed, exist and are unique.
The last but one line says that the whole-plane path ends at infinity. -/
def LawsExist (p : Seed) : Prop :=
  (∃! ν : Measure (WPField p.r), IsWPField ν) ∧
  (∀ (μ : ℝ) (a : CircleWord), a.ordered → ∃! ν, RadialLaw p.q μ a ν) ∧
  (∀ a : CircleWord, a.ordered → ∃! ν : Measure (Fld dWin), GFF ν id (a.harmonic p.q p.C)) ∧
  (∃! ν, PlaneLaw p.q p.ρ p.μ ν) ∧
  (∀ᵐ e ∂p.rayLaw, Tendsto (pt ∘ e.η) atTop (𝓝 pole)) ∧
  (∃! J, IsEntrance p J)

/-- The same for the objects of a proper domain: the couplings up to the exits, the exhaustion and the coupling
of the whole path. -/
def DomainExist (p : Seed) (U : Window) (m : ℂ → ℝ) : Prop :=
  (∀ V, exitWindow V U → ∃! J : Measure (ExitPair U), ExitPrescription p m V J) ∧
  Exhausts U (exhauster U) ∧
  ∃! J : Measure (MaxPair U), Maximal p U m (exhauster U) J

end IGBlueprintAudit.IV1_2

theorem IGBlueprintAudit.iv_1_2 (k α β : ℝ) (hk : flowing k) (ha : -chi k < α) :
    let p := Seed.flow k α β
    p.good ∧ p.r = fullTurn*(chi k+α) ∧ IGBlueprintAudit.IV1_2.LawsExist p ∧
    PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
    ∀ U m, properData U m → IGBlueprintAudit.IV1_2.DomainExist p U m ∧ ProperGraph p U m ∧
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U := by
  sorry
