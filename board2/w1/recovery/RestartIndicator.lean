import IGBlueprint.Lib.N21_1RestartProbability

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Convergence on a restricted event yields convergence of the masked
variables on the full probability space. -/
theorem restart_tendstoInMeasure_indicator {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {E G : Set Ω} (hG : MeasurableSet G) (hGE : G⊆E) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoInMeasure (P.restrict E) f atTop g) :
    TendstoInMeasure P (fun n => G.indicator (f n)) atTop (G.indicator g) := by
  intro ε hε
  have he (n : ℕ) : {ω | ε≤edist (G.indicator (f n) ω) (G.indicator g ω)} =
      {ω | ε≤edist (f n ω) (g ω)} ∩ G := by
    ext ω
    by_cases hw : ω∈G
    · simp [hw]
    · simp [hw,not_le.mpr hε]
  simp_rw [he,← Measure.restrict_apply' hG]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    (fun n => Measure.restrict_mono hGE le_rfl _)

end IGBlueprint.Lib.N21_1Pair
