import IGBlueprint.Lib.N30_4FinJoi
import IGBlueprint.Lib.N30_3FinClosed

/-!
# Node 30.4: one more request, without hypotheses

`rel_snoc`: `oneMoreJoin` with the proved node 30.3. `rel_ord`: for ordinary rays the relative integers inside the
components are read from the geometric record of every compact geometric run.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N30_4FinJoi

open IGBlueprint IGBlueprint.Lib.N30_4Fin

variable {n : ℕ} {d : Survey n}

/-- The frozen node 30.3, proved. -/
theorem input30_3 : Input30_3 := fun P r a b c e f g => N30_3Fin.n30_3 P r a b c e f g

/-- **One more request**, without hypotheses. -/
theorem rel_snoc (ho : d.ordinary) (m : ℕ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (r : SurveyRun d (m + 1) Ω)
    (hr : Geo P r) (h : (initRun r).relativeKnown P) : r.relativeKnown P := oneMoreJoin input30_3 ho m P r hr h

/-- **Ordinary rays**: the relative integers inside the components are read from the geometry. -/
theorem rel_ord (ho : d.ordinary) (m : ℕ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (r : SurveyRun d m Ω)
    (hr : Geo P r) : r.relativeKnown P := rel_ordinary input30_3 oneMoreJoin ho m r hr

end IGBlueprint.Lib.N30_4FinJoi
