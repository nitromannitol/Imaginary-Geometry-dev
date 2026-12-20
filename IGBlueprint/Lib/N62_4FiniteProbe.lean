import IGBlueprint.Lib.N62_4FarReady
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N5_2FlowCompletion
import InteractingSLE.Spec.Restart.FCK2TermSource

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N5_2 PiecewiseConstantBoundaryData

/-- When the holder has infinite lifetime, a finite probe sharing its
directed tail must have its terminal point on the holder after contact. -/
theorem finite_probe_endpoint_on_holder {η₁ η₂ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {s t : ℝ≥0}
    (h : AgreeAsCurvesAfter η₁ ⊤ s η₂ ζ t) (hζ : ζ≠⊤) :
    ∃ u≥s, η₁ u=η₂ ζ.toNNReal := by
  obtain ⟨a,c,ha₀,haζ,hc₀,hcζ,hend,e,he⟩ := h
  have hc : c=ζ := hend.resolve_left (fun ha=>hζ (top_unique (top_of_iso e ha hc₀ ▸ hcζ)))
  subst c
  have hmem : ζ.toNNReal∈{u : ℝ≥0 | t≤u ∧ (u:ℝ≥0∞)≤ζ} :=
    ⟨ENNReal.le_toNNReal_of_coe_le hc₀ hζ,ENNReal.coe_toNNReal_le_self⟩
  let y : {u : ℝ≥0 // t≤u ∧ (u:ℝ≥0∞)≤ζ} := ⟨ζ.toNNReal,hmem⟩
  refine ⟨e.symm y,(e.symm y).2.1,?_⟩
  simpa using (he (e.symm y)).symm

/-- The actual strict incident-height test rules out a finite terminal
point anywhere on the legal late holder tail. -/
theorem ae_probe_top_after_safe_contact {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k v : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₂ : Ω → ℝ≥0∞}
    (hv : (b.word k v 0).ready) (hF : IsFlowLine k b.value b.changes v 0 P h η₂ ζ₂) :
    ∀ᵐ ω ∂P,∀ s t : ℝ≥0,AgreeAsCurvesAfter (η₁ ω) ⊤ s (η₂ ω) (ζ₂ ω) t →
      (∀ u≥s,∀ y : ℝ,η₁ ω u=(y:ℂ) →
        (y≤v → leftLim b.value y<lam k) ∧ (v≤y → -lam k<rightLim b.value y)) → ζ₂ ω=⊤ := by
  filter_upwards [ae_flow_completion hk hv hF,Restart.FCPlumb.ae_original_terminal_bad_incident hk.1 hb hF]
    with ω hC hend s t hag hsafe
  by_contra hn
  let T := (ζ₂ ω).toNNReal
  have he : (T:ℝ≥0∞)=ζ₂ ω := ENNReal.coe_toNNReal hn
  have hT : 0<T := ENNReal.toNNReal_pos hC.2.2.1.ne' hn
  obtain ⟨him,hbad⟩ := hend T hT he
  obtain ⟨u,hu,hη⟩ := finite_probe_endpoint_on_holder hag hn
  let y := (η₂ ω T).re
  have hy : η₂ ω T=(y:ℂ) := Complex.ext rfl (by simp [him])
  have hs := hsafe u hu y (hη.trans hy)
  rcases hbad with hL|hR
  · exact not_le_of_gt (hs.1 hL.1) (by simpa using hL.2)
  · exact not_le_of_gt (hs.2 hR.1) (by simpa using hR.2)

end IGBlueprint.Lib.N62_4
