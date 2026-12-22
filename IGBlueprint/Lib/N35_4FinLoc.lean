import IGBlueprint.Lib.N35_4FinEvo
import IGBlueprint.Lib.N21_1PairChartClockCut
import IGBlueprint.Lib.N29_1InteriorChTrace
import InteractingSLE.Spec.Sec5.Aux22StripExt

/-!
# Node 35.4: a local chordal evolution misses a fixed interior point

`ae_local_miss`: the evolution before a stop is continued to a full one (`exists_integrated_of_stop`).
`trace_cut_direct`: the canonical radial chart reads the local trace itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_4FinLoc

open InteractingSLE.Sec2.Assembly2

/-- **A local chordal evolution has a trace, which misses a fixed interior point.** -/
theorem ae_local_miss {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {q : ℝ} (hq : 0 < q) (hq8 : q < 8) {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hOrd : IsOrderedForceWord xL xR)
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P F W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation F P) (fun ω => (T ω : WithTop ℝ≥0)))
    (hT0 : ∀ ω, 0 < T ω) (hTζ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω)
    (hGood : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR T ω)) {c : ℂ} (hc : c ∈ QuantumZipper.H) :
    ∀ᵐ ω ∂P, ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (W · ω) (ζ ω) η ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η t ≠ c := by
  obtain ⟨B', gW, gL, gR, ζG, hG, hEq⟩ :=
    Sec5.Aux22Strip.exists_integrated_of_stop hq hE hT hT0 hTζ hGood
  filter_upwards [hEq, N35_4FinEvo.ae_notMem_lt hq hq8 hG hc, hG.ae_exists_isGeneratingTrace hq hOrd]
    with ω he hm hgen
  obtain ⟨-, η, hη, -⟩ := hgen
  refine ⟨η, Sec7.IsGeneratingTrace.congr_lt (hη.mono_horizon he.2.1) fun t ht => (he.2.2 t ht).1,
    fun t ht => hm η hη t (lt_of_lt_of_le ht he.2.1)⟩

end IGBlueprint.Lib.N35_4FinLoc

namespace IGBlueprint.Lib.RadialChordalLaw.WinHypG

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.WinDet

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}
  (h : WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G)

include h

/-- `canon_of_trace_cut` with the trace itself: it misses each point which the local trace misses. -/
theorem trace_cut_direct {U : Ω → ℝ≥0} {ω : Ω} (hω : ω ∈ G) (hU : U ω ≤ S2 p w G cap ω)
    {η : ℝ≥0 → ℂ} {c : ℂ} (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω)
      (chartCut p a0 w G U ω : ℝ≥0∞) η)
    (hc : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (chartCut p a0 w G U ω : ℝ≥0∞) → η t ≠ c)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTU : T0 < U ω) :
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      ∀ v ∈ Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0), η' v ≠ c := by
  have hcut := h.chartCut_coe (U := U) hω
  have he : (chartCut p a0 w G U ω : ℝ≥0∞) = ENNReal.ofReal (ut p a0 w (U ω) ω) := by
    rw [← ENNReal.ofReal_coe_nnreal, hcut]
  rw [he] at hη
  have hmono := up_strictMonoOn (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω)
    (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have htr := loewner_chD_direct (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0 hTU
    (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ)) (fun v hv => by
      have hv' : (v : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω :=
        hv.trans (hmono.monotoneOn (U ω).2 (S2 p w G cap ω).2 (NNReal.coe_le_coe.2 hU))
      exact ⟨(tauW q ρ p cap a0 w g βt G v ω).2, h.ut_tauW hω hv'⟩) (fun v _ => rfl) hη
  refine ⟨_, htr.1, htr.2, fun v hv => hc _ ?_⟩
  rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hcut, Real.coe_toNNReal _ hv.1]
  exact hv.2.trans_lt (hmono (mem_Ici.2 hT0) (mem_Ici.2 (U ω).2) hTU)

end IGBlueprint.Lib.RadialChordalLaw.WinHypG
