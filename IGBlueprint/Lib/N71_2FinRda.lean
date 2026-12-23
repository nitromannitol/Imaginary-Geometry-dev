import IGBlueprint.Lib.N35_4FinLoc
import IGBlueprint.Lib.N71_2FinTrn

/-!
# Node 71.2: the tips of a local chordal evolution

`ae_local_tips`: the evolution before a stop is continued to a full one, so its tips are null.
`trace_cut_tips`: the canonical radial chart reads the local trace itself.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N71_2Fin

open InteractingSLE.Sec2.Assembly2

/-- Off a null set of times the points of `η` on `[0,a]` are interior, and form a null set. -/
def RT (a : ℝ) (η : ℝ → ℂ) : Prop :=
  ∃ N : Set ℝ, volume N = 0 ∧ (∀ v ∈ Icc 0 a, v ∉ N → η v ∈ QuantumZipper.H) ∧ volume (η '' (Icc 0 a \ N)) = 0

theorem Tips.mono {ζ ζ' : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h : Tips ζ η) (hz : ζ' ≤ ζ) : Tips ζ' η := by
  obtain ⟨N, h1, h2, h3, h4⟩ := h
  refine ⟨N, h1, h2, fun t ht => h3 t (ht.trans_le hz), measure_mono_null (image_mono ?_) h4⟩
  exact fun t ht => ⟨ht.1.trans_le hz, ht.2⟩

theorem Tips.rt {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h : Tips ζ η) {a : ℝ} (ha : ENNReal.ofReal a < ζ) :
    RT a (fun v => η v.toNNReal) := by
  obtain ⟨N, -, h2, h3, h4⟩ := h
  have hl : ∀ v ∈ Icc 0 a, ((v.toNNReal : ℝ≥0) : ℝ≥0∞) < ζ := fun v hv =>
    (ENNReal.ofReal_le_ofReal hv.2).trans_lt ha
  refine ⟨N, h2, fun v hv hN => h3 _ (hl v hv) (by rwa [Real.coe_toNNReal _ hv.1]), measure_mono_null ?_ h4⟩
  rintro _ ⟨v, ⟨hv, hN⟩, rfl⟩
  exact ⟨_, ⟨hl v hv, by rwa [Real.coe_toNNReal _ hv.1]⟩, rfl⟩

/-- **A local chordal evolution has a trace with null tips.** -/
theorem ae_local_tips (hTip : TipStep.{0}) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {q : ℝ} (hq4 : 4 < q) {nL nR : ℕ} {xL : Fin nL → ℝ}
    {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (hOrd : IsOrderedForceWord xL xR)
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} (hE : Sec2.IsSLEEvolutionUpTo q xL xR ρL ρR P F W VL VR B ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation F P) (fun ω => (T ω : WithTop ℝ≥0)))
    (hT0 : ∀ ω, 0 < T ω) (hTζ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < ζ ω)
    (hGood : ∀ᵐ ω ∂P, GoodWord ρL ρR (contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∃ η : ℝ≥0 → ℂ, IsGeneratingTrace (W · ω) (ζ ω) η ∧ Tips (ζ ω) η := by
  have hq : 0 < q := by linarith
  obtain ⟨B', gW, gL, gR, ζG, hG, hEq⟩ :=
    Sec5.Aux22Strip.exists_integrated_of_stop hq hE hT hT0 hTζ hGood
  filter_upwards [hEq, ae_tips hTip hq4 hG, hG.ae_exists_isGeneratingTrace hq hOrd]
    with ω he hm hgen
  obtain ⟨-, η, hη, -⟩ := hgen
  exact ⟨η, Sec7.IsGeneratingTrace.congr_lt (hη.mono_horizon he.2.1) fun t ht => (he.2.2 t ht).1,
    (hm η hη).mono he.2.1⟩

end IGBlueprint.Lib.N71_2Fin

namespace IGBlueprint.Lib.RadialChordalLaw.WinHypG

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc IGBlueprint.Lib.ChartInst
open IGBlueprint.Lib.WinDet

variable {Ω : Type} {mΩ : MeasurableSpace Ω}
  {𝓗 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {q μ ρ : ℝ} {p : Prm} {cap : ℝ≥0}
  {a0 : Ω → ℝ} {w g β βt : ℝ≥0 → Ω → ℝ} {m : ℝ} {G : Set Ω}
  (h : WinHypG 𝓗 P q μ ρ p cap a0 w g β βt m G)

include h

/-- The chart reads the local trace itself: its tips are null. -/
theorem trace_cut_tips {U : Ω → ℝ≥0} {ω : Ω} (hω : ω ∈ G) (hU : U ω ≤ S2 p w G cap ω)
    {η : ℝ≥0 → ℂ} (hη : IsGeneratingTrace (fun t => WE q ρ p cap a0 w g βt G t ω)
      (chartCut p a0 w G U ω : ℝ≥0∞) η)
    (ht : N71_2Fin.Tips (chartCut p a0 w G U ω : ℝ≥0∞) η)
    {T0 : ℝ} (hT0 : 0 ≤ T0) (hTU : T0 < U ω) :
    ∃ η' : ℝ → ℂ,
      IsLoewnerTraceLT (chD (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)
        (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' ∧
      ContinuousOn η' (Icc 0 (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0)) ∧
      N71_2Fin.RT (up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0) η' := by
  have hcut := h.chartCut_coe (U := U) hω
  have he : (chartCut p a0 w G U ω : ℝ≥0∞) = ENNReal.ofReal (ut p a0 w (U ω) ω) := by
    rw [← ENNReal.ofReal_coe_nnreal, hcut]
  rw [he] at hη ht
  have hmono := up_strictMonoOn (A0 := a0 ω) (ε := p.ε) (y0 := y0 p w ω)
    (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω)
  have htr := loewner_chD_direct (continuous_rp h.hwc ω) h.hε h.hεπ (h.a0_pos hω) hT0 hTU
    (τ := fun v => (tauW q ρ p cap a0 w g βt G v ω : ℝ)) (fun v hv => by
      have hv' : (v : ℝ) ≤ ut p a0 w (S2 p w G cap ω) ω :=
        hv.trans (hmono.monotoneOn (U ω).2 (S2 p w G cap ω).2 (NNReal.coe_le_coe.2 hU))
      exact ⟨(tauW q ρ p cap a0 w g βt G v ω).2, h.ut_tauW hω hv'⟩) (fun v _ => rfl) hη
  have hlt : up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 < ut p a0 w (U ω) ω :=
    hmono (mem_Ici.2 hT0) (mem_Ici.2 (U ω).2) hTU
  have hpos : 0 < ut p a0 w (U ω) ω := by
    rw [← hcut]
    by_contra hn
    have h0 : (chartCut p a0 w G U ω : ℝ) = 0 := le_antisymm (not_lt.1 hn) (NNReal.coe_nonneg _)
    have h1 : 0 ≤ up (a0 ω) p.ε (y0 p w ω) (rp w ω) T0 := by
      have := hmono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hT0) hT0
      rwa [up_zero] at this
    rw [← hcut, h0] at hlt
    exact absurd h1 (not_le.2 hlt)
  exact ⟨_, htr.1, htr.2, ht.rt ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt)⟩

end IGBlueprint.Lib.RadialChordalLaw.WinHypG
