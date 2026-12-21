import IGBlueprint.Lib.N4_1LocalChartRead

/-! A drift read only needs its geometric identities on the measurable
valid prefix set. Its indicator is measurable on the ambient space. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric
namespace IGBlueprint.Lib.N4_1

theorem measurable_indicator_of_subtype {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    {G : Set Ω} (hG : MeasurableSet G) {f : Ω → E}
    (hf : Measurable fun ω : G => f ω) : Measurable (G.indicator f) := by
  intro U hU
  have h := hG.subtype_image (hf hU)
  by_cases h0 : (0:E)∈U
  · convert h.union hG.compl using 1
    ext ω
    by_cases hω : ω∈G <;> simp [hω,h0]
  · convert h using 1
    ext ω
    by_cases hω : ω∈G <;> simp [hω,h0]

theorem measurable_subtype_of_indicator {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Zero E]
    {G : Set Ω} {f : Ω → E} (hf : Measurable (G.indicator f)) :
    Measurable fun ω : G => f ω := by
  convert hf.comp measurable_subtype_coe using 1
  funext ω
  exact (indicator_of_mem ω.property f).symm

set_option maxHeartbeats 400000 in
theorem measurable_indicator_chart_drift {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {G : Set Ω} (hG : MeasurableSet G) (q : ℝ) (b : ι → ℝ)
    {f : Ω → ℂ → ℂ} {w a W R : Ω → ℝ} {v V : ι → Ω → ℝ}
    (hw : Measurable (G.indicator w)) (hv : ∀ i, Measurable (G.indicator (v i)))
    (hW : Measurable (G.indicator W)) (hV : ∀ i, Measurable (G.indicator (V i)))
    (ha : Measurable (G.indicator a)) (hR : Measurable (G.indicator R))
    (hsec : Measurable (G.indicator fun ω => deriv (deriv (f ω)) (w ω)))
    (ha' : ∀ ω∈G, deriv (f ω) (w ω)=a ω)
    (hW' : ∀ ω∈G, f ω (w ω)=W ω) (hV' : ∀ ω∈G, ∀ i, f ω (v i ω)=V i ω)
    (hn : ∀ ω∈G, ∀ i, w ω≠v i ω → f ω (w ω)≠f ω (v i ω))
    (hh : ∀ ω∈G, ∃ r>0, DifferentiableOn ℂ (f ω) (ball (w ω:ℂ) r)) :
    Measurable (G.indicator fun ω => chartDrift q b (f ω) (w ω) (fun i => (v i ω:ℂ)) (R ω)) := by
  apply measurable_indicator_of_subtype hG
  exact measurable_local_chart_drift q b (measurable_subtype_of_indicator hw)
    (fun i => measurable_subtype_of_indicator (hv i))
    (measurable_subtype_of_indicator hW) (fun i => measurable_subtype_of_indicator (hV i))
    (measurable_subtype_of_indicator ha) (measurable_subtype_of_indicator hR)
    (measurable_subtype_of_indicator hsec)
    (fun ω => ha' ω ω.property) (fun ω => hW' ω ω.property)
    (fun ω => hV' ω ω.property) (fun ω => hn ω ω.property) (fun ω => hh ω ω.property)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_indicator_chart_drift
