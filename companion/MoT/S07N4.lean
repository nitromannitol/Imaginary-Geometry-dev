import MoT.S07N4E
import MoT.S07N4H

/-!
#, piece 7.4: case 1, the reversed driver is forward SLE up to the last passage (text 10-reverse, lines 56 to 66)
-/

set_option autoImplicit false
noncomputable section

namespace MoT.S07N4

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **7.4, existence.** For `w > k/2` the killed reverse driver exists and reaches its first collision at a finite time, with `1/Z`
integrable up to and including this time; on the same space there is an independent variable of any prescribed law. -/
theorem exists_killed : ∀ {γ w z₀ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hz : 0 < z₀) (s : IGBlueprint.Side)
    {Y : Type} [MeasurableSpace Y] (ν : MeasureTheory.Measure Y) [MeasureTheory.IsProbabilityMeasure ν],
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω) (𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ) (B U V : ℝ≥0 → Ω → ℝ)
      (T : Ω → ℝ≥0) (y : Ω → Y), MeasureTheory.IsProbabilityMeasure P ∧ MoT.Sk07.Killed γ w s z₀ P 𝓕 B U V T ∧
        IGBlueprint.HasLawOn P y ν ∧ ProbabilityTheory.Indep (MeasurableSpace.comap y inferInstance) (⨆ t, 𝓕 t) P := exists_killed_aux

open scoped MeasureTheory ProbabilityTheory Set Filter Topology NNReal ENNReal Real Classical in
/-- **7.4.** The marked reverse driver with `r = k + 2 - w`, read backwards from its first collision `T`, with `T`, has the law of the
driver and the force point of the chord `SLE_k(w-2)`, stopped at the last time at which their distance is `z₀`, with this time. -/
theorem reversed_driver : ∀ {γ w z₀ : ℝ} (hγ : γ ∈ Set.Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hz : 0 < z₀) {s : IGBlueprint.Side} {word : IGBlueprint.Word}
    (hword : MoT.Sk07.OneForce s (w - 2) word)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {𝓕 : MeasureTheory.Filtration ℝ≥0 mΩ}
    {B U V : ℝ≥0 → Ω → ℝ} {T : Ω → ℝ≥0} (h : MoT.Sk07.Killed γ w s z₀ P 𝓕 B U V T),
    ProbabilityTheory.IdentDistrib (fun ω => (T ω, MoT.Sk07.revPath (U · ω) (V · ω) (T ω)))
      (fun a : IGBlueprint.Stage => (MoT.Sk07.lastAt s z₀ a, MoT.Sk07.fwdPath s a (MoT.Sk07.lastAt s z₀ a))) P (IGBlueprint.stageLaw (γ ^ 2) word) := reversed_driver_aux

end MoT.S07N4
