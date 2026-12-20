import IGBlueprint.Lib.N3_2ActualPair
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N5_2S
import InteractingSLE.Spec.Supplement.SB4SewCompare

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Supp9B

/-- Ordered proper completions at every cutoff of two complete curves give
their actual closed Jordan sides. The conclusion includes available real
contacts as well as the interior. -/
theorem complete_order_of_prefixes {L R : ℝ≥0→ℂ}
    (hL : IsProperCurve L) (hR : IsProperCurve R)
    (hL0 : L 0=0) (hR0 : R 0=0)
    (h : ∀ s t,HasOrderedProperCompletions R s L t) :
    range L⊆closedLeftSide R ∧ range R⊆closedRightSide L := by
  have hS (s t : ℝ≥0) (ht : (t:ℝ≥0∞)≤⊤) :
      Theorem14.SB.IsOneSided (R '' Icc 0 s ∪ Complex.ofReal '' Icc 0 0) L t := by
    obtain ⟨R',L',hR',hL',hord⟩ := h s t
    have hR'0 : R' 0=0 := (hR'.2.2.2.2 0 bot_le).trans hR0
    have hL'0 : L' 0=0 := (hL'.2.2.2.2 0 bot_le).trans hL0
    have hside := range_subset_closedRightSide
      (isProperCurve_of_isProperCompletion hR') (isProperCurve_of_isProperCompletion hL')
      (by simp [hR'0]) (by simp [hL'0]) (by simp [hR'0,hL'0]) hord
    refine ⟨L',hL',?_⟩
    rintro z (⟨u,hu,rfl⟩|⟨x,hx,rfl⟩)
    · exact hside ⟨u,hR'.2.2.2.2 u hu.2⟩
    · have hx0 : x=0 := le_antisymm hx.2 hx.1
      rw [hx0,Complex.ofReal_zero]
      exact hside ⟨0,hR'0⟩
  have hleft : range L⊆closedLeftSide R := by
    have h' := Theorem14.SB.available_subset_closedLeftSide_of_prefix_comparisons
      (ζ:=⊤) hR hR0 le_rfl (by simpa using hL0) hS
    rintro _ ⟨t,rfl⟩
    exact h' ⟨t,show (t:ℝ≥0∞)≤⊤ from le_top,rfl⟩
  exact ⟨hleft,range_subset_closedRightSide hR hL (by simp [hR0]) (by simp [hL0])
    (by simp [hR0,hL0]) hleft⟩

/-- A legal actual flow with proper completions at every finite cutoff
is itself proper on its infinite lifetime. -/
theorem ae_proper_of_complete_prefixes {Ω : Type} [MeasurableSpace Ω]
    {k : ℝ} (hk : flowing k) {D : Steps} {θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω→HField} {η : Ω→ℝ≥0→ℂ} {ζ : Ω→ℝ≥0∞}
    (hw : (D.word k 0 θ).legal)
    (hf : IsFlowLine k D.value D.changes 0 θ P H η ζ)
    (hp : ∀ᵐ ω ∂P,∀ t : ℝ≥0,∃ γ,IsProperCompletion (η ω) t γ) :
    ∀ᵐ ω ∂P, IsProperCurve (η ω) ∧ η ω 0=0 := by
  filter_upwards [N5_2.ae_life_top hk.1 hw hf,N5_2.ae_continuousOn hf,
    N5_2.ae_injective hk hw hf,N5_2.ae_transient hk.1 hw.1 hf,
    InteractingSLE.Sec7.Prop74Pocket.IsFlowLine.ae_apply_zero hf,hp] with ω htop hcont hinj htr hzero hpre
  refine ⟨⟨?_,hinj,?_,N2_8Transfer.tendsto_norm_of_pole (htr htop)⟩,by simpa using hzero⟩
  · apply continuousOn_univ.1
    simpa [htop] using hcont
  · intro t
    obtain ⟨γ,hγ⟩ := hpre t
    rw [←hγ.2.2.2.2 t le_rfl]
    exact hγ.2.2.1 t

end IGBlueprint.Lib.N3_2
