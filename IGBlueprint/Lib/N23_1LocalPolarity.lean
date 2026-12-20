import IGBlueprint.Lib.N23_1InitialPolarity
import InteractingSLE.Spec.Sec5.Aux22StripExt

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE

/-- A local chordal evolution of a legal word avoids a nonseed point
measurably chosen from its initial filtration, at every time strictly
before the local horizon. Complete at the positive good stop, preserve
initial measurability under augmentation, and identify both traces on
the common open lifetime. -/
theorem ae_local_initial_real_point_polar {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hk : flowing k) (hw : w.legal)
    (hE : Sec2.IsSLEEvolutionUpTo k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord w.ρL w.ρR (Sec2.Assembly2.contWord W VL VR T ω))
    {Y : Ω → ℝ} (hY : Measurable[𝓕 0] Y) :
    ∀ᵐ ω ∂P, Y ω ≠ 0 → ∀ η : ℝ≥0 → ℂ,
      IsGeneratingTrace (fun t => W t ω) (τ ω) η → ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ ω → η t ≠ (Y ω : ℂ) := by
  obtain ⟨B',gW,gL,gR,ζ,hG,hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  have hY' : Measurable[(usualAugmentation 𝓕 P) 0] Y := hY.mono (Ito.le_usualAugmentation 𝓕 P 0) le_rfl
  have hpol := ae_initial_real_point_polar hk hw hG hY'
  have hgen := IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk.1 hw.1
  filter_upwards [hEq,hpol,hgen,hG.2.2.2.2] with ω he hpol hgen hpath
  intro hY0 η hη t ht
  obtain ⟨-,η',hη',-⟩ := hgen
  have hl : τ ω ≤ ζ ω := he.2.1
  have hηg : IsGeneratingTrace (fun s => gW s ω) (τ ω) η :=
    Sec7.IsGeneratingTrace.congr_lt hη fun s hs => (he.2.2 s hs).1.symm
  have hη'g : IsGeneratingTrace (fun s => gW s ω) (τ ω) η' := hη'.mono_horizon hl
  have hc : ContinuousOn (fun s => gW s ω) {s | (s : ℝ≥0∞) < τ ω} :=
    hpath.2.2.2.1.mono fun _ hs => lt_of_lt_of_le hs hl
  have heq : η t = η' t :=
    (hηg.trace_eq hc hpath.1 ht).symm.trans (hη'g.trace_eq hc hpath.1 ht)
  rw [heq]
  exact hpol hY0 η' hη' t (ht.trans_le hl)

end IGBlueprint.Lib.N23_1
