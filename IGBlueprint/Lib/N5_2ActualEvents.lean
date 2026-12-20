import IGBlueprint.Lib.N5_2JointClosing
import InteractingSLE.Spec.AuditFix.BoundaryContactInputs

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE

/-- The two centered curves in the original experiment obey the actual
joint conditional bank and reversed closing statements. -/
theorem ae_actual_bank_closing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) (h41 : N4_6.Launch41 k) {b : Steps} (hb : b.valid)
    (hu : (b.word k u θ).ready) (hv : (b.word k v θ).ready)
    {H₀ : Ω → HField} {A B : Ω → Curve} {s : Side} (hy : v-u∈s.ray)
    (hA : BoundaryLine k b u θ P H₀ A) (hB : BoundaryLine k b v θ P H₀ B) :
    ∀ᵐ ω ∂P,
      BankEvent k u v θ b s ((A ω).map (translate (-u))) ((B ω).map (translate (-v))) ∧
      ClosingEvent k v u θ b s.opp ((B ω).map (translate (-v))) ((A ω).map (translate (-u))) := by
  have hy' : u-v∈s.opp.ray := by
    change 0<s.sign*(v-u) at hy
    change 0<s.opp.sign*(u-v)
    rw [N6_6.opp_sign]
    linarith only [hy,show -(s.sign)*(u-v)=s.sign*(v-u) by ring]
  obtain ⟨HA,hTA,hPA⟩ := pathOf_boundary_all hk.1 hA
  obtain ⟨HB,hTB,hPB⟩ := pathOf_boundary_all hk.1 hB
  have hFwd := ae_paired_bank hk h41 hb hu hv hy (recentered_word_law hk.1 hA hB)
  have hRev := ae_paired_closing hk h41 hb hv hu hy' (recentered_word_law hk.1 hB hA)
  have hGA := (N5_4.fieldGraph_graphPath hk.1 hu.1).2
  have hGB := (N5_4.fieldGraph_graphPath hk.1 hv.1).2
  rw [←hPA.2] at hFwd hGA
  rw [←hPB.2] at hRev hGB
  filter_upwards [ae_of_ae_map hPA.1 hFwd,ae_of_ae_map hPB.1 hRev,
    ae_of_ae_map hPA.1 hGA,ae_of_ae_map hPB.1 hGB] with ω hf hr ha hb'
  have he₁ : pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) (HA ω)=HB ω := by
    rw [translate_eq_pullAdd (hTA ω),translate_eq_pullAdd (hTB ω),recenter_comp]
  have he₂ : pullAdd hWin (fun z=>z+(u-v:ℝ)) (fun _=>0) (HB ω)=HA ω := by
    rw [translate_eq_pullAdd (hTA ω),translate_eq_pullAdd (hTB ω),recenter_comp]
  change BankEvent k u v θ b s ((A ω).map (translate (-u)))
    (graphPath k (b.word k v θ) (pullAdd hWin (fun z=>z+(v-u:ℝ)) (fun _=>0) (HA ω))) at hf
  change ClosingEvent k v u θ b s.opp ((B ω).map (translate (-v)))
    (graphPath k (b.word k u θ) (pullAdd hWin (fun z=>z+(u-v:ℝ)) (fun _=>0) (HB ω))) at hr
  rw [he₁,hb'] at hf
  rw [he₂,ha] at hr
  exact ⟨hf,hr⟩

/-- W8 gives a first chronological contact in both available records,
regardless of which of the two fixed seeds lies to the left. -/
theorem ae_chronological_contact {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k u v θ : ℝ} (hk : flowing k) (huv : u≠v) {b : Steps} (hb : b.valid)
    {H₀ : Ω → HField} (hh : IsGFFWithBoundaryData P H₀ b.value b.changes)
    {η₁ η₂ : Ω → ℝ≥0 → ℂ} {ζ₁ ζ₂ : Ω → ℝ≥0∞}
    (hA : IsFlowLine k b.value b.changes u θ P H₀ η₁ ζ₁)
    (hB : IsFlowLine k b.value b.changes v θ P H₀ η₂ ζ₂) :
    ∀ᵐ ω ∂P, (∃ s t : ℝ≥0,(s:ℝ≥0∞)≤ζ₁ ω ∧ (t:ℝ≥0∞)≤ζ₂ ω ∧ η₁ ω s=η₂ ω t) →
      ∃ s t,IsFirstContact (η₁ ω) (ζ₁ ω) (η₂ ω) (ζ₂ ω) s t := by
  rcases lt_or_gt_of_ne huv with huv|hvu
  · filter_upwards [AuditFix.ContactInputs.w8FirstContact k hk.1 hk.2 b.value b.changes hb v u θ θ huv
        (lt_add_of_pos_right θ Real.pi_pos) P H₀ hh η₂ η₁ ζ₂ ζ₁ hB hA] with ω hω h
    obtain ⟨s,t,hs,ht,he⟩ := h
    obtain ⟨t',s',hc⟩ := hω ⟨t,s,ht,hs,he.symm⟩
    exact ⟨s',t',hc.2.1,hc.1,hc.2.2.1.symm,fun s t hs ht he=>
      ⟨(hc.2.2.2 t s ht hs he.symm).2,(hc.2.2.2 t s ht hs he.symm).1⟩⟩
  · exact AuditFix.ContactInputs.w8FirstContact k hk.1 hk.2 b.value b.changes hb u v θ θ hvu
      (lt_add_of_pos_right θ Real.pi_pos) P H₀ hh η₁ η₂ ζ₁ ζ₂ hA hB

end IGBlueprint.Lib.N5_2
