import IGBlueprint.Lib.N15_1Components
import IGBlueprint.Lib.N15_1Version
import IGBlueprint.Lib.N15_1Pocket
import IGBlueprint.Lib.CondKernelAe

/-! Move the absence of repeated common visits through disintegration.
The projected event is analytic after replacing the walks by their
countable dense codes and the driver by a live version. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE InteractingSLE.Theorem14

variable {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {b : Steps} {h : Ω → HField}
  {X : Ω → Stage} {E : History Ω} {K : ℝ}

theorem measurable_repeat_walks (hK : 4 < K) (hb : b.valid)
    (hgff : IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : IsCenteredCounterflowDriver (dual K) P h (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    NullMeasurableSet {ω | RepeatedCommon (boundaryWalkSet (dual K) b E .right ω)
      (boundaryWalkSet (dual K) b E .left ω) (X ω).η} P := by
  obtain ⟨F,hF,hFR⟩ := walk_code hb hE .right
  obtain ⟨G,hG,hGL⟩ := walk_code hb hE .left
  obtain ⟨_,_,_,𝓕,VL,VR,B,_,hC⟩ :=
    GW2Cone.isFlowLineDriver_counterflowData (dual_pos hK) hb hgff hcf
  have hall : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧
      IsGeneratingTrace (X ω).W ⊤ (X ω).η := by
    filter_upwards [hlife,ae_context P b h X E hK hb hgff hcf hlife hE] with ω hl hc
    obtain ⟨⟨γR,γL,eR,eL,hR,hL⟩,hf⟩ := hc
    obtain ⟨hW,h0,hg,-⟩ := hf γR γL eR eL hR hL
    exact ⟨hl.1,hW,h0,hg⟩
  obtain ⟨f,hf,he,hall'⟩ := measurable_good_version hall
  have hm := measurable_live_comp hC.1.2.1 hf (fun ω => (hall' ω).1)
  have hη := measurable_eta_live (Y := X ∘ f) hm (fun ω => (hall' ω).2.1)
    (fun ω => (hall' ω).2.2.1) (fun ω => (hall' ω).2.2.2)
  have hN := nullMeasurableSet_repeated P hF hG
    (R := fun ω => closure (range (F ω))) (L := fun ω => closure (range (G ω)))
    (fun _ => rfl) (fun _ => rfl) (γ := fun ω => (X (f ω)).η)
    (fun ω => GW4Reg.continuous_of_isGeneratingTrace_top (hall' ω).2.2.2) hη
  refine hN.congr ?_
  filter_upwards [he,hFR,hGL] with ω hω hr hl
  simp only [hω, id_eq, hr, hl]

theorem all_entries (hK : 4 < K) : EntryOnceCase K := by
  intro Ω mΩ hΩ P hP b h X E hb hgff hcf hlife hE
  have hc := ae_context P b h X E hK hb hgff hcf hlife hE
  have hd := conditional_components (X := X) (b := b) hK hb hgff hcf hlife hE
  have hn : ∀ᵐ ω ∂P, ¬ RepeatedCommon (boundaryWalkSet (dual K) b E .right ω)
      (boundaryWalkSet (dual K) b E .left ω) (X ω).η := by
    refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := walksPast (dual K) b E) ?_ ?_
    · simpa only [not_not] using
        measurable_repeat_walks (X := X) (b := b) hK hb hgff hcf hlife hE
    filter_upwards [hd,CondKernelAe.ae_ae_condExpKernel (m := walksPast (dual K) b E) hc] with ω₀ hd₀ hc₀
    filter_upwards [hd₀,hc₀] with ω hdata hctx
    obtain ⟨⟨γR,γL,eR,eL,hR,hL⟩,hf⟩ := hctx
    obtain ⟨hW,h0,hg,hno,hB,hs,-⟩ := hf γR γL eR eL hR hL
    rw [← eR,← eL] at hdata ⊢
    exact no_repeated_common hW h0 hg hno hB hs (pocketStep _ _ _ _ hW h0 hg hno hB hs hdata)
  filter_upwards [hc,hn] with ω hctx hnr γR γL eR eL hR hL
  obtain ⟨_,_,hg,_,hB,-⟩ := hctx.2 γR γL eR eL hR hL
  rw [← eR,← eL] at hnr
  exact entryOnce_of_no_repeated hg hB hnr

end IGBlueprint.Lib.N15_1
