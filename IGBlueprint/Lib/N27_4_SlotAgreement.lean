import IGBlueprint.Lib.N27_4_SlotDefs

/-! The graph of a gate line read from the slot field (Node 27.4, card 183). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem slot_agreement {g : GatePair} {k x θ : ℝ} (hk : flowing k)
    (hg : g.steps.valid) (hf : g.freeAt k x θ) {N : Nest} (hN : N.valid)
    {W : Window} (hw : W ≤ hWin)
    (hs : (fun z => z + (x : ℂ)) '' points N.middle.inside ⊆ points W) :
    let A := N4_6.idLaunch (g.steps.word k x θ)
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧ A.agreement N k G ∧
      (g.steps.law.map (restrictField W)).map (slotField W N x θ k) = openingLaw k N A ∧
      ∀ᵐ h ∂g.steps.law, G (slotField W N x θ k (restrictField W h)) =
        ((g.steps.line k x θ h).map (translate (-x))).through N.inner.edge.trace := by
  intro A
  have hr : (g.steps.word k x θ).ready := freeAt_word_ready hk.1 hg hf
  have hA : A.valid N := N4_6.idLaunch_valid hN hr
  obtain ⟨G, hGm, hGa, -⟩ := N5_2.fixed_launch_graph hk.1 (n4_1 k hk.1).1 hN hA
    (N4_6.idLaunch_matches N k _)
  obtain ⟨s1, s2⟩ := slot_field hN hw x θ k hs
  have hmid : N.middle.inside ≤ hWin := N37_3.inside_le_hWin hN.2.1
  have hT : Measurable (Exist.flowField x (θ * chi k)) :=
    InteractingSLE.Exist.measurable_flowField x _
  have hrw : Measurable (restrictField W : HField → Fld W) := N25_2.measurable_restrictField hw
  have hrN : Measurable (restrictField N.middle.inside : HField → Fld N.middle.inside) :=
    N25_2.measurable_restrictField hmid
  haveI := N4_1.isProbabilityMeasure_paired hk.1 hr.1
  have hsnd : (paired k (g.steps.word k x θ)).map Prod.snd = (g.steps.word k x θ).field k :=
    N4_1.paired_snd' hk.1 hr.1
  have hfl : g.steps.law.map (Exist.flowField x (θ * chi k)) = (g.steps.word k x θ).field k :=
    N42_1WordField.word_flow_field_law hg hk.1 x θ
  refine ⟨G, hGm, hGa, ?_, ?_⟩
  · have e1 : slotField W N x θ k ∘ restrictField W =
        restrictField N.middle.inside ∘ Exist.flowField x (θ * chi k) := funext s2
    rw [Measure.map_map s1 hrw, e1, ← Measure.map_map hrN hT, hfl, ← hsnd,
      Measure.map_map hrN measurable_snd]
    exact congrArg (fun F => (paired k (g.steps.word k x θ)).map F)
      (funext fun p => (N4_6.localField_id hN k (g.steps.word k x θ) p.2).symm)
  · have h1 : ∀ᵐ p ∂paired k (g.steps.word k x θ), G (restrictField N.middle.inside p.2) =
        (graphPath k (g.steps.word k x θ) p.2).through N.inner.edge.trace := by
      filter_upwards [hGa.1, N4_1.ae_paired_geom hk.1 hr.1,
        (N5_4.fieldGraph_graphPath hk.1 hr.1).2] with p h1 h2 h3
      rw [h3, ← N4_6.segment_id hN hr h2.1 h2.2,
        ← N4_6.localField_id hN k (g.steps.word k x θ) p.2]
      exact h1
    have h2 : ∀ᵐ h ∂(g.steps.word k x θ).field k, G (restrictField N.middle.inside h) =
        (graphPath k (g.steps.word k x θ) h).through N.inner.edge.trace := by
      rw [← hsnd]
      exact AeFactor.ae_map_of_ae measurable_snd
        (p := fun h : HField => G (restrictField N.middle.inside h) =
          (graphPath k (g.steps.word k x θ) h).through N.inner.edge.trace) h1
    rw [← hfl] at h2
    filter_upwards [ae_of_ae_map hT.aemeasurable h2] with h h4
    have e3 : translate (-(x : ℂ)) ∘ translate (x : ℂ) = id := by
      funext z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg (fun w : ℂ => (w : Sph)) (add_neg_cancel_right z (x : ℂ))
    have e2 : (g.steps.line k x θ h).map (translate (-(x : ℂ))) =
        graphPath k (g.steps.word k x θ) (Exist.flowField x (θ * chi k) h) := by
      change ((graphPath k (g.steps.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ))
        (fun _ => θ * chi k) h)).map (translate (x : ℂ))).map (translate (-(x : ℂ))) = _
      rw [N42_1Translation.pullAdd_translate, N17_2Chart.map_map isCompact_univ isCompact_univ
        (subset_univ _) (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _)
        (N5_2.continuous_translate _).continuousOn, e3, N1_1.map_id]
    rw [s2 h, h4, e2]

end IGBlueprint.Lib.N27_4
