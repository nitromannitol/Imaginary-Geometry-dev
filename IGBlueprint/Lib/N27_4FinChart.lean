import IGBlueprint.Lib.N27_4FinPairing
import IGBlueprint.Lib.N4_5J

/-!
# Node 27.4: the chart at the first contact

`clock_trace`: the traces read in the chart are the lines after the first contact. `pull_chart`:
the field of the chart is a coordinate change of the field. `meas_chart_at`: the inverse chart is
measurable at random points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N27_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 InteractingSLE InteractingSLE.Restart
open QuantumZipper (Hbar)

theorem clock_trace {γ η : ℝ≥0 → ℂ} {U : ℝ≥0∞} {c : ℝ≥0 → ℝ≥0} {ψ : ℂ → ℂ} {s₀ : ℝ≥0}
    (hc : ContinuousOn γ {u | (u : ℝ≥0∞) ≤ U}) (h1 : StrictMonoOn c {u | (u : ℝ≥0∞) ≤ U})
    (h2 : c '' {u | (u : ℝ≥0∞) ≤ U} = {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ⊤})
    (h3 : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → γ u ∈ Hbar) (h4 : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ U → η (c u) = ψ (γ u))
    (hf : Tendsto (fun t => ‖η t‖) atTop atTop) (hn : ∃ M : ℝ, ∀ w ∈ Hbar, ‖ψ w - w‖ ≤ M) :
    (∀ z ∈ (completedTrace γ U).finiteTrace, ∃ s ≥ s₀, ψ z = η s) ∧
      ∀ s ≥ s₀, ∃ z ∈ (completedTrace γ U).finiteTrace, ψ z = η s := by
  have hsur : ∀ s ≥ s₀, ∃ u : ℝ≥0, (u : ℝ≥0∞) ≤ U ∧ c u = s := fun s hs => by
    have : s ∈ c '' {u | (u : ℝ≥0∞) ≤ U} := by rw [h2]; exact ⟨hs, le_top⟩
    obtain ⟨u, hu, he⟩ := this
    exact ⟨u, hu, he⟩
  have hU : U = ⊤ := by
    by_contra hne
    lift U to ℝ≥0 using hne with v
    obtain ⟨u, hu, he⟩ := hsur (max s₀ (c v) + 1) ((le_max_left _ _).trans le_self_add)
    have h5 : c u ≤ c v := h1.monotoneOn hu (le_refl (v : ℝ≥0∞)) (ENNReal.coe_le_coe.1 hu)
    rw [he] at h5
    have h6 : c v < max s₀ (c v) + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
    exact absurd h5 (not_le.2 h6)
  subst hU
  have hct : Tendsto c atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨u, hu, he⟩ := hsur (max s₀ b) (le_max_left _ _)
    filter_upwards [eventually_ge_atTop u] with v hv
    exact (le_max_right s₀ b).trans (he ▸ h1.monotoneOn hu (show ((v : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top) hv)
  obtain ⟨M, hM⟩ := hn
  have hγ : Tendsto (fun u => ‖γ u‖) atTop atTop := by
    refine tendsto_atTop_mono (fun u => ?_) ((hf.comp hct).atTop_add (tendsto_const_nhds (x := -M)))
    have h5 := hM _ (h3 u le_top)
    have h6 : ‖η (c u)‖ ≤ ‖ψ (γ u) - γ u‖ + ‖γ u‖ := by
      rw [h4 u le_top]
      calc ‖ψ (γ u)‖ = ‖(ψ (γ u) - γ u) + γ u‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    show ‖η (c u)‖ + -M ≤ ‖γ u‖
    linarith
  have hr : Regular γ ⊤ := ⟨hc, fun _ =>
    OnePoint.tendsto_coe_infty.comp (by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact (α := ℂ)]
      exact tendsto_norm_atTop_iff_cobounded.1 hγ)⟩
  rw [finiteTrace_completed hr]
  constructor
  · rintro z ⟨u, hu, rfl⟩
    have h5 : c u ∈ {s | s₀ ≤ s ∧ (s : ℝ≥0∞) ≤ ⊤} := h2 ▸ mem_image_of_mem c hu
    exact ⟨c u, h5.1, (h4 u hu).symm⟩
  · intro s hs
    obtain ⟨u, hu, he⟩ := hsur s hs
    exact ⟨γ u, ⟨u, hu, rfl⟩, by rw [← h4 u hu, he]⟩

/-- The chart transport is a coordinate change of the field. -/
theorem pull_chart {c : Chart} (hc : c.IsConformal)
    (hl : ContinuousOn (fun w => c.2.2 (c.2.1 w)) QuantumZipper.H) (σ : ℝ) (h : HField) :
    pullAdd hWin c.2.1 (fun z => σ * c.2.2 (c.2.1 z)) h = Chart.chartTransport hc 1 0 σ h := by
  have hℓ := Chart.locallyIntegrableOn_of_continuousOn hl
  have hd : ∀ z ∈ QuantumZipper.H, deriv c.1 (c.2.1 z) * deriv c.2.1 z = 1 := fun z hz => by
    have hfz : c.2.1 z ∈ c.dom := hc.inv_mem_dom hz
    have hd1 : DifferentiableAt ℂ c.1 (c.2.1 z) :=
      hc.differentiableOn_fwd.differentiableAt (c.dom.isOpen.mem_nhds hfz)
    have hd2 : DifferentiableAt ℂ c.2.1 z := hc.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)
    have hid : HasDerivAt (c.1 ∘ c.2.1) 1 z := by
      refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
      exact hc.2.2 w hw
    exact (hd1.hasDerivAt.comp z hd2.hasDerivAt).unique hid
  have hT : PullAdd c.2.1 (fun z => σ * c.2.2 (c.2.1 z)) h (Chart.chartTransport hc 1 0 σ h) := by
    intro φ
    refine ⟨Chart.pushTest hc φ, ?_, fun z hz => ?_, ?_⟩
    · have h1 := Chart.tsupport_pushTest_subset hc φ
      rw [hc.coe_dom] at h1
      exact h1
    · have hfz : c.2.1 z ∈ c.dom := hc.inv_mem_dom hz
      have e1 : c.1 (c.2.1 z) = z := hc.2.2 z hz
      rw [Chart.pushTest_apply_of_mem hc φ hfz, e1, mul_comm _ (φ z), mul_assoc, ← mul_pow, ← norm_mul,
        hd z hz, norm_one, one_pow, mul_one]
    · rw [Chart.chartTransport_apply hc hℓ, one_mul, zero_mul, add_zero, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only
      ring
  have hspec : PullAdd c.2.1 (fun z => σ * c.2.2 (c.2.1 z)) h (pullAdd hWin c.2.1 _ h) :=
    Classical.epsilon_spec ⟨_, hT⟩
  ext φ
  obtain ⟨ψ, hψs, hψ, hk⟩ := hspec φ
  obtain ⟨ψ', hψ's, hψ', hk'⟩ := hT φ
  have hunique : ∀ χ : HTest, tsupport χ ⊆ c.2.1 '' points hWin →
      (∀ z ∈ points hWin, χ (c.2.1 z) * ‖deriv c.2.1 z‖ ^ 2 = φ z) →
      χ = Chart.pushTest hc φ := fun χ hχs hχ => by
    refine Chart.eq_pushTest hc hχs fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hy
    have e1 : c.1 (c.2.1 z) = z := hc.2.2 z hz
    have hn : ‖deriv c.1 (c.2.1 z)‖ ^ 2 * ‖deriv c.2.1 z‖ ^ 2 = 1 := by
      rw [← mul_pow, ← norm_mul, hd z hz, norm_one, one_pow]
    show χ (c.2.1 z) = φ (c.1 (c.2.1 z)) * ‖deriv c.1 (c.2.1 z)‖ ^ 2
    rw [e1, ← hχ z hz, mul_assoc, mul_comm (‖deriv c.2.1 z‖ ^ 2), hn, mul_one]
  rw [hk, hk', hunique ψ hψs hψ, hunique ψ' hψ's hψ']

/-- The inverse chart is measurable at random points of the half-plane. -/
theorem meas_chart_at {Ω : Type} [MeasurableSpace Ω] {d : PairData Ω} (hd : d.IsMeasGood) {μ : Measure Ω}
    {p : Ω → ℂ} (hp : AEMeasurable p μ) (hpH : ∀ ω, p ω ∈ QuantumZipper.H) :
    AEMeasurable (fun ω => (d.chart ω).2.1 (p ω)) μ := by
  obtain ⟨hdom, hfwd, -⟩ := hd.chart_measurability
  have h1 : Measurable (Function.uncurry fun (i : QuantumZipper.H) (ω : Ω) => (d.chart ω).2.1 (i : ℂ)) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun i => ?_
    · exact ((hd.isConformal_chart ω).1.continuousOn).comp_continuous continuous_subtype_val fun i => i.2
    · exact Sec7.Lemma72B.measurable_inv_apply hd.isConformal_chart hdom hfwd i.2
  have h2 : AEMeasurable (fun ω => ((⟨p ω, hpH ω⟩ : QuantumZipper.H), ω)) μ :=
    (hp.subtype_mk).prodMk aemeasurable_id
  exact h1.comp_aemeasurable h2

end IGBlueprint.Lib.N27_4Fin
