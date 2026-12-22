import IGBlueprint.Lib.N28_4Meet
import IGBlueprint.Lib.N28_2Defs

/-! The contact rule for two rays with two different seeds in the plane, at any two angles
(IG 12060–80 and 13074–98). Node 28.4 uses it for equal angles, node 29.11 for any two. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_4

/-- The rule at every meeting of two passages, read on whatever lifts: the raised offsets differ
as the offsets of the two passages do, up to whole periods. -/
def MeetRuleAt (k : ℝ) (a b : Passage) : Prop :=
  ∀ s t, a.pos s = b.pos t → ∃ A B : Passage, Tame A ∧ Tame B ∧ A.pos = a.pos ∧ B.pos = b.pos ∧
    (∃ j : ℤ, B.offset - A.offset = b.offset - a.offset + j * period k) ∧
    (A.sameIn B s t → A.matchedIn B k s t ∧ A.matchedOut B k s t) ∧
    (¬ A.sameIn B s t → A.rule B k s t)

/-- For passages with equal offsets this is the rule of node 28.4. -/
theorem meetRuleAt_iff {k : ℝ} {a b : Passage} (h : a.offset = b.offset) :
    MeetRuleAt k a b ↔ MeetRule k a b := by
  unfold MeetRuleAt MeetRule
  simp only [h, sub_self, zero_add]

/-- Two samples with distinct seeds `z` and `w` and angles `θ` and `φ` of one field in the plane
are tame passages and obey the rule at every meeting, almost surely. -/
def TwoSeedRule (k θ φ : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
    (h : Ω → Fld b.U), b.fits (.flow k 0 0) → b.U = ⊤ →
    IsProbabilityMeasure P → HasLawOn P h b.law →
    ∀ (z w : ℂ) (X Y : Ω → Ray), z ≠ w →
      RaySample b (.flow k 0 0) P z θ h X →
      RaySample b (.flow k 0 0) P w φ h Y →
      ∀ᵐ x ∂P, Tame (Passage.ray ⊤ z (X x) k θ) ∧ Tame (Passage.ray ⊤ w (Y x) k φ) ∧
        MeetRuleAt k (Passage.ray ⊤ z (X x) k θ) (Passage.ray ⊤ w (Y x) k φ)

/-- The input of the proof of the rule above `8/3`: a test with all visits seen (node 28.2). -/
def HighInput (k : ℝ) : Prop :=
  8/3 < k → ∃ R : N27_5.Test, N27_5.Sites (Seed.flow k 0 0).q R ∧
    N28_2.AllVisits (.flow k 0 0) R

end IGBlueprint.Lib.N28_4
