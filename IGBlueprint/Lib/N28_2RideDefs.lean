import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.S27ArrivalData

/-! Helpers that ride along a passage, for the bridge of node 28.2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5

/-- The helper `b` follows `a` on `[r,s]` through the time change `f`, at fresh
times and with the same real secants. -/
def Rides (a b : Passage) (k r s : ℝ) (f : ℝ → ℝ) : Prop :=
  r < s ∧ Icc r s ⊆ a.I ∧ StrictMonoOn f (Icc r s) ∧ ContinuousOn f (Icc r s) ∧
  (∀ x ∈ Icc r s, f x ∈ b.I ∧ b.fresh (f x) ∧ b.pos (f x) = a.pos x) ∧
  ∀ x ∈ Icc r s, ∀ᶠ y in 𝓝 (x,x), y.1 ∈ Icc r s → y.2 ∈ Icc r s → y.1 < y.2 →
    a.offset + chi k * a.arg y.1 y.2 = b.offset + chi k * b.arg (f y.1) (f y.2)

/-- One helper of the list passes through `a s` with the local reading of `a`. -/
def Hit (k : ℝ) (a : Passage) (rows : Set Passage) (s : ℝ) : Prop :=
  ∃ c ∈ rows, ∃ w, c.fresh w ∧ c.pos w = a.pos s ∧ SameRead k a c s w

def Confines (k : ℝ) (rows : Set Passage) : Prop :=
  ∀ b ∈ rows, ∀ r u v, r < u → u < v → b.freshInterval r v →
    ∀ O ∈ 𝓝 (b.pos r), ∃ b' ∈ rows, b.confinedHelper b' k r u v O

def Follow (k : ℝ) (rows : Set Passage) : Prop :=
  ∀ b ∈ rows, ∀ b' ∈ rows, ∀ s t, b.freshAt b' s t →
    b.matchedIn b' k s t → b.matchedOut b' k s t

end IGBlueprint.Lib.N28_2
