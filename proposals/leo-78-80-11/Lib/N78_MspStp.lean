import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N47_3FinFst
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N37_3Opening

/-!
# Node 78.1, the Markov step: the first three steps of `SeedLineSpec`

`graphStep`: the boundary line is a function of the field. `seenProperStep`: window and mean seen from an interior point are proper data.
`seenLawStep`: the field seen from an interior point has the law of the field of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Msp

open IGBlueprint IGBlueprint.E3

theorem moving_ordered (p : PairParameters) (j : Bool) : (movingWord p j).ordered := by
  cases j
  · exact N3_2.ordered_adj _ _
  · exact N3_2.ordered_adj _ _

theorem mean_harmonic (q : ℝ) (w : Word) : Harmonic H (w.mean q) := (N37_3.mean_spec q w).1

/-- Step G. -/
theorem graphStep : GraphStep := fun p hp j => N47_3Fin.graph_spec hp.1.1 (moving_ordered p j)

/-- Step P, for each word. -/
theorem seen_proper (q θ : ℝ) (w : Word) {z : ℂ} (hz : z ∈ H) : properData (around hWin z) (seenMean q θ w z) :=
  N25_6Fin.proper_around (m := fun v => w.mean q v + θ * (Seed.flow q 0 0).σ)
    (fun v hv => (mean_harmonic q w v hv).add (InnerProductSpace.harmonicAt_const _)) hz

/-- Step P. -/
theorem seenProperStep : SeenProperStep := fun p _ j θ _ hz => seen_proper p.q θ (movingWord p j) hz

theorem seen_meas (q θ : ℝ) (z : ℂ) : Measurable (seenFrom q θ z) := N28_2Fin.measurable_moveField N28_2Fin.around_maps

/-- Step S1, for each word. -/
theorem seen_law {q : ℝ} (hq : flowing q) (θ : ℝ) (w : Word) {z : ℂ} (hz : z ∈ H) :
    (w.field q).map (seenFrom q θ z) = (maximal (Seed.flow q 0 0) (around hWin z) (seenMean q θ w z)).map Prod.snd := by
  rw [N27_6Fin.max_snd (N25_6Fin.good_flow hq) (seen_proper q θ w hz)]
  exact N28_2Fin.moveField_law N6_4Fin.greenian_hWin (N25_2.continuousOn_of_harmonic (mean_harmonic q w))

/-- Step S1. -/
theorem seenLawStep : SeenLawStep := fun p hp j θ z hz =>
  ⟨(seen_meas p.q θ z).aemeasurable, seen_law hp.1 θ (movingWord p j) hz⟩

end IGBlueprint.Lib.N78_Msp
