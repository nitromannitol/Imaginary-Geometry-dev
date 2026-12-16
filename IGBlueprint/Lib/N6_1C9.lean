import IGBlueprint.Ends
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N2_5Stage
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Spec.Supplement.GB6LifeBase

/-!
# Node 6.1: the passive word and the box

A copy, free of the statement file of section 6, of the passive word `wP = (1, 0)`, the single box
`B̄(1, r)` and the readiness of `wP` from the library of node 2.9, followed by the stopped-path
facts of that library (`N6_1C9P`, `N6_1C9T`, `N6_1C9M`), so that node 6.1 does not import its own
statement.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N6_1C

open IGBlueprint

/-- The passive word. -/
def wP : Word := ⟨[], [(1, 0)]⟩

/-- The single box `B̄(1, r)`. -/
def box (r : ℝ) : Boxes := ⟨1, fun _ => 1, fun _ => r⟩

theorem not_threshold {w : Word} (hl : w.left = []) (hr : ∀ i, w.xR i ≠ 0) :
    ¬ InteractingSLE.ForceWord.ThresholdCondition w.ρL w.ρR 0 w.xL w.xR := by
  have h1 : (∑ i ∈ Finset.univ.filter (fun i => w.xL i = 0), w.ρL i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := i.2
    simp [hl] at this
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => w.xR i = 0), w.ρR i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact absurd (Finset.mem_filter.1 hi).2 (hr i)
  rintro (h | h)
  · rw [h1] at h
    norm_num at h
  · rw [h2] at h
    norm_num at h

theorem ready_wP : wP.ready := by
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i j _ => ?_, fun i => ?_⟩, not_threshold rfl fun i => ?_⟩
  · have := i.2; simp [wP] at this
  · have := i.2; simp [wP] at this
  · fin_cases i; fin_cases j; exact le_rfl
  · fin_cases i; simp [Word.xR, wP]
  · fin_cases i; simp [Word.xR, wP]

end IGBlueprint.Lib.N6_1C
