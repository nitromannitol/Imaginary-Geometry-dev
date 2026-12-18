import IGBlueprint.Lib.N21_1PairChartLocalPath
import IGBlueprint.Lib.ChartTrace

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.WinDet

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The chart clock of an original-clock stop, before the pole exit.
Set the observed time to zero off the initial event. -/
def chartCut (p : Prm) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ)
    (G : Set Ω) (U : Ω → ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω∈G then (ut p a0 w (U ω) ω).toNNReal else 0

namespace WinHypG

variable {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}
  (h : WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G)

include h

theorem chartCut_coe {U : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G) :
    (chartCut p a0 w G U ω:ℝ)=ut p a0 w (U ω) ω := by
  have hu : 0 ≤ ut p a0 w (U ω) ω :=
    up_nonneg (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) (U ω).2
  simp only [chartCut,hω,ite_true,Real.coe_toNNReal _ hu]

theorem clkW_eq_chartCut {U : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G)
    (hU : U ω ≤ S2 p w G cap ω) :
    clkW q ρ p cap a0 w g βt G ω (U ω)=chartCut p a0 w G U ω := by
  rw [h.clkW_of_mem hω,min_eq_left hU,sub_self,add_zero,h.chartCut_coe hω]

theorem chartCut_mono {U V : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G)
    (hU : U ω ≤ S2 p w G cap ω) (hV : V ω ≤ S2 p w G cap ω) :
    chartCut p a0 w G U ω ≤ chartCut p a0 w G V ω ↔ U ω ≤ V ω := by
  rw [← NNReal.coe_le_coe,← h.clkW_eq_chartCut hω hU,← h.clkW_eq_chartCut hω hV,
    (h.clkW_strictMono ω).le_iff_le]

theorem chartCut_lt {U V : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G)
    (hU : U ω ≤ S2 p w G cap ω) (hV : V ω ≤ S2 p w G cap ω) :
    chartCut p a0 w G U ω < chartCut p a0 w G V ω ↔ U ω < V ω := by
  rw [← NNReal.coe_lt_coe,← h.clkW_eq_chartCut hω hU,← h.clkW_eq_chartCut hω hV,
    (h.clkW_strictMono ω).lt_iff_lt]

theorem isStoppingTime_chartCut {U : Ω → ℝ≥0}
    (hU : IsStoppingTime 𝓗 (fun ω => (U ω:WithTop ℝ≥0)))
    (hUb : ∀ ω∈G,U ω ≤ S2 p w G cap ω) :
    IsStoppingTime (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (fun ω => (chartCut p a0 w G U ω:WithTop ℝ≥0)) := by
  intro v
  have hle := IsStoppingTime.measurableSet_stopping_time_le hU (h.isStoppingTime_invClk v)
  have he : {ω | (chartCut p a0 w G U ω:WithTop ℝ≥0) ≤ v}=
      (G ∩ {ω | (U ω:WithTop ℝ≥0) ≤ ZhanGT4.invClock (clkW q ρ p cap a0 w g βt G) v ω}) ∪ Gᶜ := by
    ext ω
    simp only [mem_setOf_eq,mem_union,mem_inter_iff,mem_compl_iff,WithTop.coe_le_coe,h.invClock_eq]
    by_cases hω : ω∈G
    · simp only [hω,true_and,not_true_eq_false,or_false]
      rw [← NNReal.coe_le_coe,← h.clkW_eq_chartCut hω (hUb ω hω),← h.clkW_tauW v ω,
        (h.clkW_strictMono ω).le_iff_le]
    · simp [chartCut,hω]
  rw [he]
  exact ((h.measurableSet_G_tc v).inter hle).union (h.measurableSet_G_tc v).compl

theorem inverse_clock_cut {U : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G)
    (hU : U ω ≤ S2 p w G cap ω) :
    IGBlueprint.Lib.ChartPath.IsInvClock (a0 ω) p.ε (y0 p w ω) (rp w ω) (U ω)
      (fun v => (tauW q ρ p cap a0 w g βt G v.toNNReal ω:ℝ)) := by
  intro v hv
  have hv' : (v.toNNReal:ℝ) ≤ ut p a0 w (U ω) ω := by
    simpa only [ut,Real.coe_toNNReal _ hv.1] using hv.2
  have hτ : tauW q ρ p cap a0 w g βt G v.toNNReal ω ≤ U ω := by
    rw [← (h.clkW_strictMono ω).le_iff_le,h.clkW_tauW,h.clkW_eq_chartCut hω hU,h.chartCut_coe hω]
    exact hv'
  have hmono := up_strictMonoOn (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω)
    (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have hv'' : v∈Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) (S2 p w G cap ω)) :=
    ⟨hv.1,hv.2.trans (hmono.monotoneOn (U ω).2 (S2 p w G cap ω).2 (NNReal.coe_le_coe.2 hU))⟩
  exact ⟨⟨(tauW q ρ p cap a0 w g βt G v.toNNReal ω).2,NNReal.coe_le_coe.2 hτ⟩,(h.inv hω v hv'').2⟩

/-- A traced chordal evolution through a cropped clock gives precisely
the canonical radial chart trace on every strictly earlier finite
original-clock window. -/
theorem canon_of_trace_cut {U : Ω → ℝ≥0} {ω : Ω} (hω : ω∈G)
    (hU : U ω ≤ S2 p w G cap ω) {η : ℝ≥0 → ℂ}
    (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω)
      (chartCut p a0 w G U ω:ℝ≥0∞) η)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTU : T0 < U ω) :
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) := by
  have he : (chartCut p a0 w G U ω:ℝ≥0∞)=ENNReal.ofReal (ut p a0 w (U ω) ω) := by
    rw [← ENNReal.ofReal_coe_nnreal,h.chartCut_coe hω]
  rw [he] at hη
  have hmono := up_strictMonoOn (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω)
    (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  refine IGBlueprint.Lib.ChartInst.loewner_chD (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0 hTU
    (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω:ℝ)) (fun v hv => ?_) (fun v _ => rfl) hη
  have hv' : (v:ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω :=
    hv.trans (hmono.monotoneOn (U ω).2 (S2 p w G cap ω).2 (NNReal.coe_le_coe.2 hU))
  exact ⟨(tauW q ρ p cap a0 w g βt G v ω).2,h.ut_tauW hω hv'⟩

end WinHypG

end IGBlueprint.Lib.RadialChordalLaw
