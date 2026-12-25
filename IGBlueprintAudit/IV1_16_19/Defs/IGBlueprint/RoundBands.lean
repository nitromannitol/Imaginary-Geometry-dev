import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Bands
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Arms
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PreSlit
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.HighSlit
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.CounterBands

/-! Copies from `IGBlueprint/RoundBands.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev BankPair := Side → Curve

namespace BankPair

def contacts (Z : BankPair) := (Z .left).trace ∩ (Z .right).trace
def rim (Z : BankPair) := (Z .left).trace ∪ (Z .right).trace

def across (Z : BankPair) (C : Chamber) (s : Side) :=
  (Z s).between C.leave C.enter

def fits (Z : BankPair) (C : Chamber) (f : SphereMap) :=
  StripChart f C.U C.leave C.enter ∧ ∀ s, bank f s = (Z.across C s).openTrace

def disks (Z : BankPair) : Set Chamber :=
  {C | C.enter ∈ Z.contacts ∧ C.leave ∈ Z.contacts ∧
   (∀ s, (Z s).precedes C.leave C.enter) ∧
   ∃ f, Z.fits C f}

def occupied (Z : BankPair) := ⋃ C ∈ Z.disks, C.U
def closed (Z : BankPair) := Z.occupied ∪ Z.rim

def ordered (Z : BankPair) (X : Curve) :=
  (∀ s, (Z s).Simple ∧ (Z s).start = X.finish ∧ (Z s).finish = X.start) ∧
  (∀ x ∈ Z.contacts, ∀ y ∈ Z.contacts,
    (Z .left).precedes x y ↔ (Z .right).precedes x y) ∧
  (∀ c : Curve, c.Simple → ¬ c.trace ⊆ Z.contacts) ∧
  (∀ s, ∀ z ∈ (Z s).trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ (Z.across C s).openTrace) ∧
  (∀ C ∈ Z.disks, ∀ B ∈ Z.disks, C ≠ B → Disjoint C.U B.U) ∧
  Tiled X Z.disks ∧ (∀ s, BackwardsOn X (Z s)) ∧
  (∀ C ∈ Z.disks, ∀ B ∈ Z.disks, C ≠ B →
    (C.prior B X ↔ (Z .left).precedes B.enter C.leave)) ∧
  (∀ z ∈ Z.contacts, X.visits z = 1) ∧
  (∀ z ∈ X.trace \ Z.contacts, ∃! C ∈ Z.disks, z ∈ closure C.U ∧ X.times z ⊆ C.interval X) ∧
  IsClosed Z.closed ∧ IsConnected Z.closedᶜ ∧ frontier Z.closed = Z.rim

def projected (Z : BankPair) (f : SphereMap) : BankPair := fun s => (Z s).map f

def bandLaw (Z : BankPair) (K : ℝ) (X : Curve) :=
  Z.ordered X ∧ Z.closed = planarFill X.trace ∧ Z.closed ⊆ closure disc ∧
  (8 ≤ K → X.trace = Z.closed)

/-- Lift the whole closed band by one logarithm, keeping both
incidences at a common point. For a complete walk the end over
zero is the compactifying point of the log plane. -/
def inCover (Z : BankPair) (u : ℂ) (X : Curve) :=
  ∀ j : ℤ, ∃ l : SphereMap,
    l X.start = pt (((2*u.arg+j*fullTurn : ℝ) : ℂ)*Complex.I) ∧
    l (pt 0) = pole ∧ ContinuousOn l Z.closed ∧ InjOn l Z.closed ∧
    (∀ z ∈ Z.closed \ {pt 0}, l z ≠ pole ∧ logPoint (value (l z)) = z) ∧
    let Y := Z.projected l
    Y.ordered (X.map l) ∧ Y.closed = l '' Z.closed ∧
    (pt 0 ∉ Z.closed → Y.closed = planarFill (X.map l).trace) ∧
    Y.disks = (fun C => C.image l) '' Z.disks

end BankPair

end IGBlueprint

end

end
