import IGBlueprint.Lib.N23_1LocalPolarity
import IGBlueprint.Lib.N2_8

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint InteractingSLE

/-- The actual local chordal trace is injective and every real
contact after launch is a strict record on its side. Complete the
legal word at the positive good stop, and identify the generating
traces throughout the common open lifetime. -/
theorem ae_local_trace_records {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {k : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0∞} (hk : flowing k) (hw : w.legal)
    (hE : Sec2.IsSLEEvolutionUpTo k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B τ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (T ω : WithTop ℝ≥0))
    (hT0 : ∀ ω, 0 < T ω) (hTτ : ∀ᵐ ω ∂P, (T ω : ℝ≥0∞) < τ ω)
    (hgood : ∀ᵐ ω ∂P, Sec2.Assembly2.GoodWord w.ρL w.ρR (Sec2.Assembly2.contWord W VL VR T ω)) :
    ∀ᵐ ω ∂P, ∀ η : ℝ≥0 → ℂ, IsGeneratingTrace (fun t => W t ω) (τ ω) η →
      InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) < τ ω} ∧
      (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < τ ω → (η t).im = 0 →
        ∃ s : Side, (η t).re ∈ s.ray ∧
          ∀ u : ℝ≥0, u < t → (η u).im = 0 → s.sign*(η u).re < s.sign*(η t).re) := by
  obtain ⟨B',gW,gL,gR,ζ,hG,hEq⟩ := Sec5.Aux22Strip.exists_integrated_of_stop hk.1 hE hT hT0 hTτ hgood
  have hI := Theorem15.aux25Statement k hk.1 hk.2 w.xL w.xR w.ρL w.ρR hw.1 P
    (usualAugmentation 𝓕 P) gW gL gR B' ζ hG
  have hgen := IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hG) hk.1 hw.1
  have hζ := Theorem14.GW0.ae_lifetime_eq_top_of_neg_two_lt hw.1 (N6_3.leftAdm hw) (N6_3.rightAdm hw) hG
  filter_upwards [hEq,hI,hgen,hζ,hG.2.2.2.2] with ω he hI hgen hζ hp
  intro η hη
  obtain ⟨-,η',hη',-⟩ := hgen
  have hl : τ ω ≤ ζ ω := he.2.1
  have hηg : IsGeneratingTrace (fun s => gW s ω) (τ ω) η :=
    Sec7.IsGeneratingTrace.congr_lt hη fun s hs => (he.2.2 s hs).1.symm
  have hη'g : IsGeneratingTrace (fun s => gW s ω) (τ ω) η' := hη'.mono_horizon hl
  have hc : Continuous (fun s => gW s ω) := continuousOn_univ.1
    (hp.2.2.2.1.mono fun s _ => by rw [hζ]; exact ENNReal.coe_lt_top)
  have hcτ : ContinuousOn (fun s => gW s ω) {s | (s : ℝ≥0∞) < τ ω} := hc.continuousOn
  have hηeq (t : ℝ≥0) (ht : (t : ℝ≥0∞) < τ ω) : η t = η' t :=
    (hηg.trace_eq hcτ hp.1 ht).symm.trans (hη'g.trace_eq hcτ hp.1 ht)
  have hinj : InjOn η' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := hI η' hη'
  let a : Stage := { W := fun s => gW s ω, V := fun _ _ _ => 0, life := ζ ω, η := η' }
  have hSimple : N2_8.SimpleStage a := N2_8.simpleStage_of hη' hc hp.1 hinj
  refine ⟨?_,?_⟩
  · intro u hu v hv hev
    exact hinj (hu.le.trans hl) (hv.le.trans hl) ((hηeq u hu).symm.trans (hev.trans (hηeq v hv)))
  · intro t ht htτ him
    have him' : (η' t).im = 0 := by rw [← hηeq t htτ]; exact him
    obtain ⟨s,hs⟩ := hSimple.2.1 t ht (htτ.trans_le hl) him'
    refine ⟨s,?_ ,fun u hu huim => ?_⟩
    · rw [hηeq t htτ]
      exact hs.2.1
    · have huτ := (ENNReal.coe_lt_coe.2 hu).trans htτ
      rw [hηeq u huτ,hηeq t htτ]
      exact hs.2.2 u hu (by change (η' u).im = 0; rwa [← hηeq u huτ])

end IGBlueprint.Lib.N23_1
