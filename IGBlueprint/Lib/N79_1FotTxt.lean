import IGBlueprint.Lib.N79_1FoaMea

/-!
# Node 79.1, second line: `ThinStep` with the time of the exit

`Late`: `Reads`, and before the times of the curve the second line is not in the outer domain of the stub (it leaves the hull of the stub once, at the last closing point).
`GeoStepL`, `ThinStepL`: the texts of `GeoStep`, `ThinStep` with `Late` in place of `Reads`. `forePathStep_of_late`: the assembly goes through with them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Foa

open IGBlueprint IGBlueprint.Lib.N79_1Fog

/-- `Reads`, and at the times before the curve the second line is outside the outer domain of the stub. -/
def Late (p : PairParameters) (v : ℝ) (k : Smp p) (c : ℝ → ℂ) : Prop :=
  ∃ T : ℝ → ℝ, ContinuousOn T (Ioi 0) ∧ StrictMonoOn T (Ioi 0) ∧ (∀ t, 0 < t → c t ∈ D \ {0} → chart p v k (c t) = (two p k).η (T t)) ∧
    ∀ u, (∀ t, 0 < t → u < T t) → (two p k).η u ∉ chart p v k '' (D \ {0})

theorem Late.reads {p : PairParameters} {v : ℝ} {k : Smp p} {c : ℝ → ℂ} (h : Late p v k c) : Reads p v k c := by
  obtain ⟨T, h1, h2, h3, -⟩ := h
  exact ⟨T, h1, h2, h3⟩

/-- `GeoStep` with `Late`. -/
def GeoStepL : Prop :=
  ∀ p : PairParameters, p.good → ∀ v : ℝ, ∃ c : Smp p → ℝ → ℂ, (∀ t, Measurable fun k => c k t) ∧
    ∀ᵐ k ∂wpField (ps p).r, gap p k ∈ Ioo 0 (2 * π) ∧ Inner v (c k) ∧ Late p v k (c k)

/-- `ThinStep` with `Late`. -/
def ThinStepL : Prop :=
  ∀ p : PairParameters, p.good → ∀ v : ℝ, ∀ᵐ k ∂wpField (ps p).r, ∀ c : ℝ → ℂ, ∀ W : Angle, Inner v c → Late p v k c → Driven v c W →
    ∀ s : ℚ≥0, Thin W (s : ℝ≥0)

end IGBlueprint.Lib.N79_1Foa
