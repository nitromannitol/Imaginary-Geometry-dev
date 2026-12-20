import IGBlueprint.Lib.N5_2CompletionData
import IGBlueprint.Lib.N5_2StrictRealRead
import IGBlueprint.Lib.N5_2FullBoundary
import IGBlueprint.Lib.N5_2SeedAvoid

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE

/-- Actual ready flow lines possess a simple normalized completion with
only a possible new outward real ray after their available trace. -/
theorem ae_flow_completion {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k x θ : ℝ} (hk : flowing k) {b : Steps}
    (hw : (b.word k x θ).ready) {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, let γ := fun t=>η ω t-x
      Regular γ (ζ ω) ∧ InjOn γ {t | (t:ℝ≥0∞)≤ζ ω} ∧ 0<ζ ω ∧
      γ 0=0 ∧ (completedTrace γ (ζ ω)).Simple ∧
      (completedTrace γ (ζ ω)).start=pt 0 ∧ (completedTrace γ (ζ ω)).trace⊆closure half ∧
      (ζ ω≠⊤ → (γ (ζ ω).toNNReal).im=0) ∧ CompletionData (completedTrace γ (ζ ω)) := by
  have hco := ae_continuousOn hF
  have htr := ae_transient hk.1 hw.1 hF
  have hi := Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hF
  have htip := Theorem14.SB.Vr.ae_tip_bad_of_isFlowLine hF
  obtain ⟨h',F,W,VL,VR,B,-,hC,hgen⟩ := hF
  have hE := evolves_flow hC.1
  filter_upwards [hco,htr,hi,htip,hC.1.2.2.2.2,hgen,hE.2.2.2.2.2,
    hC.1.ae_tendsto_threshold hk.1] with ω hco htr hi htip hpath hgen hword hlim
  dsimp only
  let γ := fun t=>η ω t-(x:ℂ)
  have hr : Regular γ (ζ ω) := regular_sub_any ⟨hco,htr⟩ x
  have hinj : InjOn γ {t | (t:ℝ≥0∞)≤ζ ω} := by
    intro s hs t ht he
    apply hi hs ht
    exact sub_left_injective he
  have hpos : 0<ζ ω := pos_iff_ne_zero.2 fun he=>hw.2 (hword.isForcePath.threshold_of_eq_zero he)
  have hs := ct_simple hr hinj (ct_capacity_positive hr hinj hpos)
  have hstart : (completedTrace γ (ζ ω)).start=pt 0 := by
    rw [completedTrace_eq]
    change (Curve.ofRaw (rawOf (ctFun γ (ζ ω)))).start=pt 0
    have hp (v : unitInterval) : rawOf (ctFun γ (ζ ω)) v=ctFun γ (ζ ω) v := N1_2.ofFun_spec (continuousOn_ctFun hr) v
    rw [N4_3Rep.start_ofRaw,hp]
    change ctFun γ (ζ ω) 0=pt 0
    rw [ctFun_zero]
    change pt (η ω 0-x)=pt 0
    exact congrArg pt hgen.1
  have hH : (completedTrace γ (ζ ω)).trace⊆closure half := by
    rw [completedTrace_eq,N4_1.trace_ofFun_closed (continuousOn_ctFun hr)]
    rintro z ⟨r,hr',rfl⟩
    by_cases r1 : r<1
    · rw [ctFun,if_pos r1]
      exact N4_5.pt_mem_closure_half (Sec7.IsGeneratingTrace.mem_Hbar hgen hpath.2.2.2.1 hpath.1
        ((ENNReal.coe_toNNReal_le_self).trans (min_le_left _ _)))
    · rw [ctFun,if_neg r1]
      split_ifs
      · exact N4_5.pole_mem_closure_half
      · exact N4_5.pt_mem_closure_half (Sec7.IsGeneratingTrace.mem_Hbar hgen hpath.2.2.2.1 hpath.1 ENNReal.coe_toNNReal_le_self)
  have hterm (hfin : ζ ω≠⊤) : (γ (ζ ω).toNNReal).im=0 := (htip hpos hfin).1
  have hlimit (T : ℝ≥0) (hT : (T:ℝ≥0∞)=ζ ω) : ∃ a : ℝ,Tendsto (fun t=>W t ω) (𝓝[<] T) (𝓝 a) := by
    have hTpos : 0<T := by exact_mod_cast (hT.symm ▸ hpos)
    obtain ⟨a,l,r,hl,-⟩ := hlim T hTpos hT
    exact ⟨a,hl.fst_nhds⟩
  exact ⟨hr,hinj,hpos,hgen.1,hs,hstart,hH,hterm,
    completion_of_live_driver hr hinj hpos hgen hpath.2.2.2.1 hpath.1 hlimit hs hstart hH hterm⟩

end IGBlueprint.Lib.N5_2
