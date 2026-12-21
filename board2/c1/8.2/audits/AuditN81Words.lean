import IGBlueprint.S08
import IGBlueprint.Lib.N8_2Prem
-- C1 audit: the unfolded Lib premise is exactly the word-level clause of the frozen n8_1.
open IGBlueprint
example (k : ℝ) (hk : ordinary k) : Lib.N8_2Prem.N81Words k := (n8_1 k hk).1
example (k : ℝ) (h : Lib.N8_2Prem.N81Words k) :
    ∀ (w : Word) (v : ℕ → Word), Moving w v → AllowedSplits k w v →
      ∃ (J : ℕ → MeasureTheory.Measure (Stage × Stage)) (ε : ℕ → ℝ),
        JoinedStages k w v J ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        HighProb J (fun n p => Align (ε n) p.1 p.2) := h
#print axioms Lib.N8_2Prem.N81Words
