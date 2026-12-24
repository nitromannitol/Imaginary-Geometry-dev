import IGBlueprint.Lib.N78_1PiecesGlue
import IGBlueprint.Lib.N78_KmvWrd

/-!
# The explicit mean of the field given the (stopped) flow line: words for means_exist (w3, for s1)

`flowMean q w c` is a function of the word and of the curve alone (the stopped curve, or the whole curve when
`S = ∅`; `S` does not enter). It is read off a run `a` of the word which traces `c`: capacity driving `a.W`,
force points solving the Loewner equation. At `z` it is the library's `couplingMean` (bounded harmonic extension
of `∓π/√q`-step data at the centred force points, composed with `f_t`, minus `χ arg f_t'`), taken along the times
before `z` is swallowed, in the limit. So the values on the real line are the heights of the word, on the two sides
of the path `∓λ' + χ·winding`, and in the swallowed components the limit at the swallowing time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The value does not depend on the run chosen. -/
theorem flowMean_eq_runMean (q : ℝ) (w : Word) (c : Curve) (a : Stage) (ha : IsRunOf w c a) (z : ℂ)
    (hz : z ∈ QuantumZipper.H) : flowMean q w c z = runMean q w a z := by
  sorry

theorem measurable_flowMean (q : ℝ) (hq : 0 < q) (hq4 : q < 4) :
    Measurable fun x : Word × Curve × ℂ => flowMean q x.1 x.2.1 x.2.2 := by
  sorry

/-- The explicit mean is a stopped mean, for every closed `S`; `S = ∅` is the whole curve. -/
theorem flowMean_stopped (q : ℝ) (hq : 0 < q) (hq4 : q < 4) (w : Word) (hw : w.ready) (S : Set Sph)
    (hS : IsClosed S) : StoppedMean q w S (flowMean q w) := by
  sorry

end IGBlueprint.E3
