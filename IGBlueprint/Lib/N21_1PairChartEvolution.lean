import IGBlueprint.Lib.N21_1PairChartClockCut

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RadialChordalLaw

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.WinDet

/-- A cropped chart is a local chordal evolution through the exact
radial continuation clock. Only the actual live contact test is
required before this clock. -/
theorem WinHypG.isSLEEvolutionUpTo_of_cut {Ω : Type} {mΩ : MeasurableSpace Ω}
    {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ' c : ℝ}
    {p : Prm} {cap : ℝ≥0} {a0 : Ω → ℝ} {w Fp β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}
    {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    (h : WinHypG 𝓗 P q μ ρ' p cap a0 w (gArtP ρ' Fp) β βt m G) (hρ : ρ' ≠ 0)
    (hnat : ρ'=c+∑ i,ρL i+∑ i,ρR i) (hPG : ∀ᵐ ω ∂P,ω∈G)
    {U : Ω → ℝ≥0} (hU : IsStoppingTime 𝓗 (fun ω => (U ω:WithTop ℝ≥0)))
    (hUb : ∀ ω∈G,U ω≤S2 p w G cap ω)
    (gL : Fin nL → ℝ≥0 → Ω → ℝ) (gR : Fin nR → ℝ≥0 → Ω → ℝ)
    (hgLm : ∀ i,StronglyAdapted 𝓗 (gL i)) (hgLc : ∀ i ω,Continuous (gL i · ω))
    (hgRm : ∀ i,StronglyAdapted 𝓗 (gR i)) (hgRc : ∀ i ω,Continuous (gR i · ω))
    (hforce : ∀ ω∈G,∀ r∈Icc (0:ℝ) (U ω:ℝ),rp Fp ω r=
      c*Zp p.ε (ChartProc.y0 p w ω) (rp w ω) r+∑ i,ρL i*kg (rp (gL i) ω) r+
      ∑ i,ρR i*kg (rp (gR i) ω) r)
    (hgapL : ∀ ω∈G,∀ i,GapOn (rp w ω) (rp (gL i) ω) (U ω))
    (hgapR : ∀ ω∈G,∀ i,GapOn (rp w ω) (rp (gR i) ω) (U ω))
    (hsideL : ∀ ω∈G,∀ i,Real.sin (bb p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0)<0)
    (hsideR : ∀ ω∈G,∀ i,0 < Real.sin (bb p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0))
    (hordL : ∀ ω∈G,∀ r∈Icc (0:ℝ) (U ω:ℝ),Antitone fun i => rp (gL i) ω r)
    (hordR : ∀ ω∈G,∀ r∈Icc (0:ℝ) (U ω:ℝ),Monotone fun i => rp (gR i) ω r)
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    (hxL : ∀ ω∈G,∀ i,Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0=xL i)
    (hxR : ∀ ω∈G,∀ i,Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0=xR i)
    (hLive : ∀ ω∈G,∀ r : ℝ≥0,r < U ω →
      ¬ ForceWord.ThresholdCondition ρL ρR (Wh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) r)
        (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) r)
        (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) r)) :
    Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P
      (Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono)
      (WE q ρ' p cap a0 w (gArtP ρ' Fp) βt G)
      (fun i => VEm q ρ' p cap a0 w (gArtP ρ' Fp) βt G (gL i))
      (fun i => VEm q ρ' p cap a0 w (gArtP ρ' Fp) βt G (gR i))
      (BE q ρ' p cap a0 w (gArtP ρ' Fp) βt G) (fun ω => (chartCut p a0 w G U ω:ℝ≥0∞)) := by
  let 𝓘 := Zhan.Retarget.timeChangeFilt 𝓗 h.isStoppingTime_invClk h.invClk_mono
  have hCut := h.isStoppingTime_chartCut hU hUb
  have hAlive (t : ℝ≥0) : MeasurableSet[𝓘 t] {ω | (t:ℝ≥0∞)<(chartCut p a0 w G U ω:ℝ≥0∞)} := by
    simpa only [mem_setOf_eq,WithTop.coe_le_coe,ENNReal.coe_lt_coe,Set.compl_setOf,not_le] using (hCut t).compl
  have hAdapt {Y : ℝ≥0 → Ω → ℝ} (hY : ∀ t,Measurable[𝓘 t] (Y t)) :
      AdaptedBefore 𝓘 (fun ω => (chartCut p a0 w G U ω:ℝ≥0∞)) Y :=
    fun t A hA => (hAlive t).inter (hY t hA)
  refine ⟨h.isFilteredBrownianReal_XW,hAdapt h.measurable_WE,
    fun i => hAdapt (h.measurable_VEm (hgLm i) (hgLc i)),
    fun i => hAdapt (h.measurable_VEm (hgRm i) (hgRc i)),?_⟩
  filter_upwards [hPG] with ω hω
  have hm := up_strictMonoOn (A0 := a0 ω) (ε := p.ε) (y0 := ChartProc.y0 p w ω)
    (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have hUp : up (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (U ω) ≤
      up (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (S2 p w G cap ω) :=
    hm.monotoneOn (U ω).2 (S2 p w G cap ω).2 (NNReal.coe_le_coe.2 (hUb ω hω))
  have hwp : WordPath q ρ' c p.ε (ChartProc.y0 p w ω) (a0 ω) (rp w ω) (rp Fp ω)
      (U ω) (fun v => (tauW q ρ' p cap a0 w (gArtP ρ' Fp) βt G v.toNNReal ω:ℝ))
      (fun s => BE q ρ' p cap a0 w (gArtP ρ' Fp) βt G s ω) ρL ρR
      (fun i => rp (gL i) ω) (fun i => rp (gR i) ω) :=
    { hw := continuous_rp h.hwc ω,
      hε := h.hε, hεπ := h.hεπ, hT := (U ω).2, hA0 := h.a0_pos hω, hρ := hρ, natural := hnat,
      force := hforce ω hω, gapL := hgapL ω hω, gapR := hgapR ω hω,
      inside := fun r hr => h.inside hω r ⟨hr.1,hr.2.trans (NNReal.coe_le_coe.2 (hUb ω hω))⟩,
      sideL := hsideL ω hω, sideR := hsideR ω hω, ordL := hordL ω hω, ordR := hordR ω hω,
      inv := h.inverse_clock_cut hω (hUb ω hω),
      cont := (NNReal.continuous_coe.comp ((h.continuous_tauW ω).comp continuous_real_toNNReal)).continuousOn,
      drive := fun s hs => by
        simpa only [Real.toNNReal_coe,rp_gArtP] using h.drive hω s (hs.trans hUp) }
  have hpath := hwp.isSLEPathUpTo_of_live (fun t ht => ?_)
  · have eL : (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gL i) ω) 0)=xL :=
      funext (hxL ω hω)
    have eR : (fun i => Vh (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (rp (gR i) ω) 0)=xR :=
      funext (hxR ω hω)
    have eζ : ENNReal.ofReal (up (a0 ω) p.ε (ChartProc.y0 p w ω) (rp w ω) (U ω))=
        (chartCut p a0 w G U ω:ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal,h.chartCut_coe hω]
      rfl
    rw [eL,eR,eζ] at hpath
    simpa only [Real.toNNReal_coe,WE,VEm] using hpath
  · have ht' := lt_of_coe_lt_ofReal ht
    have hlt : tauW q ρ' p cap a0 w (gArtP ρ' Fp) βt G t ω < U ω := by
      rw [← (h.clkW_strictMono ω).lt_iff_lt,h.clkW_tauW,h.clkW_eq_chartCut hω (hUb ω hω),h.chartCut_coe hω]
      exact ht'
    simpa only [Real.toNNReal_coe] using hLive ω hω _ hlt

end IGBlueprint.Lib.RadialChordalLaw
