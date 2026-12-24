import IGBlueprint.Lib.PrintedP5B1
import IGBlueprint.Lib.PrintedP5HeightDefs

/-!
# IG IV, Theorem 1.7: every stopped line has a mean, and so do two (input M1 of part B)

The theorems F3 and B4 take a mean `M` with `LineMean` or `PairMean` (`PrintedP5HeightDefs`). The two theorems here give
one, for one line and for two lines, at all stopping times in the sense of `LineStop`. So they hold for every truncation
which is such a time, also for the smaller of a size and a truncation if it is one, and for a truncation of one line
together with another truncation of the other line.

All clauses of `LocalRecord` hold for one `M`: the window is read from the record, the record is local, and the field
splits both given the record with the germ of the field at the set, and given the record with the mean up to the gauge.
The record is the stopped line, or the pair of the two stopped lines; it is not their set.

What is not said: that `M` is a function of the record; that the means at two pairs of stopping times fit together; and
anything on a line which does not reach the size `T`, because `LineStop` asks almost surely that it is reached.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint

/-- **M1, one line.** The line at a stopping time is a local record, and it has a mean. -/
theorem exists_lineMean {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u : ℂ} (hu : Complex.exp u ∈ points b.U) {v : ℝ}
    {F : Fld b.U → OffRay} (hF : OffGraph b p u v F) {T : Fld b.U → ℝ} (hT : LineStop b F T) :
    ∃ M : Fld b.U → Fld b.U, LineMean b F T M := by
  obtain ⟨-, -, -, M, hM⟩ := offStopped_local_germ hb hp hk h0 hu hF hT.1 hT.2
  exact ⟨M, hM⟩

/-- **M1, two lines.** Two lines of one field, each at a stopping time of its own, are together a local record, and the
pair has a mean. -/
theorem exists_pairMean {b : Background} {p : Seed} (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4)
    (h0 : 0 ∈ points b.U) {u₁ u₂ : ℂ} (hu₁ : Complex.exp u₁ ∈ points b.U) (hu₂ : Complex.exp u₂ ∈ points b.U)
    {v₁ v₂ : ℝ} {F₁ F₂ : Fld b.U → OffRay} (hF₁ : OffGraph b p u₁ v₁ F₁) (hF₂ : OffGraph b p u₂ v₂ F₂)
    {T₁ T₂ : Fld b.U → ℝ} (hT₁ : LineStop b F₁ T₁) (hT₂ : LineStop b F₂ T₂) :
    ∃ M : Fld b.U → Fld b.U, PairMean b F₁ F₂ T₁ T₂ M := by
  obtain ⟨-, -, M, hM⟩ := offStopped_local_two_germ hb hp hk h0 hu₁ hu₂ hF₁ hF₂ hT₁.1 hT₂.1 hT₁.2 hT₂.2
  exact ⟨M, hM⟩

end IGBlueprint.PrintedP5
