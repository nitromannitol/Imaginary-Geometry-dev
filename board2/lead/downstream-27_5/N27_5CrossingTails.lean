import IGBlueprint.Lib.N27_5OrderedBank
import InteractingSLE.Spec.Supplement.S10Theorem15
import InteractingSLE.Spec.Sec7.InteractionFirstContact
import InteractingSLE.Spec.Supplement.S9BTransfer
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Use the actual stopped-order conclusion of the IG I crossing
theorem. A strictly later common interior point is in its active
domain, where the two ordered proper completions retain the literal
conformal image of the physical tails. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_5CrossingTails
open InteractingSLE InteractingSLE.Supp9B

theorem isOpen_unboundedPart {U : Set ℂ} (hU : IsOpen U) : IsOpen (unboundedPart U) := by
  apply isOpen_iff_mem_nhds.2
  intro z hz
  apply mem_of_superset (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz.1))
  intro w hw
  exact ⟨connectedComponentIn_subset _ _ hw,by rwa [connectedComponentIn_eq hw]⟩

theorem isOpen_activeDomain {η₁ η₂ : ℝ≥0→ℂ} {s₀ t₀ : ℝ≥0}
    (hc₁ : ContinuousOn η₁ (Icc 0 s₀)) (hc₂ : ContinuousOn η₂ (Icc 0 t₀)) :
    IsOpen (activeDomain η₁ s₀ η₂ t₀) :=
  isOpen_unboundedPart (QuantumZipper.isOpen_H.sdiff
    ((isCompact_Icc.image_of_continuousOn hc₁).union
      (isCompact_Icc.image_of_continuousOn hc₂)).isClosed)

/-- A prescribed finite pair of available outgoing prefixes has
ordered proper completions carrying both actual tails in the same
active chart. The chart is chosen by the given strict crossing law. -/
theorem ordered_actual_tails {η₁ η₂ : ℝ≥0→ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    {s₀ t₀ : ℝ≥0} (hFirst : IsFirstContact η₁ ζ₁ η₂ ζ₂ s₀ t₀)
    (hc₁ : ContinuousOn η₁ (Icc 0 s₀)) (hc₂ : ContinuousOn η₂ (Icc 0 t₀))
    (hi₁ : InjOn η₁ {s | (s:ℝ≥0∞)≤ζ₁}) (hi₂ : InjOn η₂ {s | (s:ℝ≥0∞)≤ζ₂})
    (hCross : CrossesFromRightAt η₁ ζ₁ s₀ η₂ ζ₂ t₀)
    {u v : ℝ≥0} (hu : ((s₀+u:ℝ≥0):ℝ≥0∞)<ζ₁) (hv : ((t₀+v:ℝ≥0):ℝ≥0∞)<ζ₂) :
    let D := activeDomain η₁ s₀ η₂ t₀
    ∃ F : ℂ→ℂ,IsActiveChart D (η₁ s₀) F ∧ IsOpen D ∧
      ∃ L R : ℝ≥0→ℂ,IsProperCurve L ∧ IsProperCurve R ∧ L 0=0 ∧ R 0=0 ∧
        range L⊆closedLeftSide R ∧ range R⊆closedRightSide L ∧
        (∀ a∈Ioc 0 u,η₁ (s₀+a)∈QuantumZipper.H→
          η₁ (s₀+a)∈D ∧ L a=F (η₁ (s₀+a))) ∧
        (∀ a∈Ioc 0 v,η₂ (t₀+a)∈QuantumZipper.H→
          η₂ (t₀+a)∈D ∧ R a=F (η₂ (t₀+a))) := by
  let D := activeDomain η₁ s₀ η₂ t₀
  obtain ⟨F,hF,g₁,g₂,hg₁,hg₂,hOrd⟩ := hCross
  have hD := isOpen_activeDomain hc₁ hc₂
  obtain ⟨R,L,hR,hL,horder⟩ := hOrd u v hu hv
  have h₁₀ : (s₀:ℝ≥0∞)<ζ₁ := (ENNReal.coe_le_coe.2 (le_self_add)).trans_lt hu
  have h₂₀ : (t₀:ℝ≥0∞)<ζ₂ := (ENNReal.coe_le_coe.2 (le_self_add)).trans_lt hv
  have hF0 : Tendsto F (𝓝[D] (η₁ s₀)) (𝓝 0) := hF.2.2.1
  have hg₁₀ := hg₁ 0 (by simpa using h₁₀)
  have hg₂₀ := hg₂ 0 (by simpa using h₂₀)
  simp only [add_zero] at hg₁₀ hg₂₀
  haveI hNeBot : (𝓝[D] (η₁ s₀)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hg₁₀.1
  have hg₁zero : g₁ 0=0 := tendsto_nhds_unique hg₁₀.2 hF0
  have hg₂zero : g₂ 0=0 := by
    rw [←hFirst.2.2.1] at hg₂₀
    exact tendsto_nhds_unique hg₂₀.2 hF0
  have hL0 : L 0=0 := (hL.2.2.2.2 0 zero_le).trans hg₁zero
  have hR0 : R 0=0 := (hR.2.2.2.2 0 zero_le).trans hg₂zero
  have hLp := isProperCurve_of_isProperCompletion hL
  have hRp := isProperCurve_of_isProperCompletion hR
  have hRev : range R⊆closedRightSide L :=
    range_subset_closedRightSide hRp hLp (by simp [hR0]) (by simp [hL0]) (by simp [hR0,hL0]) horder
  have hNoReturn := hFirst.no_return hi₁ hi₂
  refine ⟨F,hF,hD,L,R,hLp,hRp,hL0,hR0,horder,hRev,?_,?_⟩
  · intro a ha hH
    have haAvail : ((s₀+a:ℝ≥0):ℝ≥0∞)<ζ₁ :=
      (ENNReal.coe_le_coe.2 (add_le_add_left ha.2 _)).trans_lt hu
    obtain ⟨haCl,haLim⟩ := hg₁ a haAvail
    have haD := Supp10.mem_activeDomain_of_notMem hc₁ hc₂ hH
      (hNoReturn.1 (s₀+a) (lt_add_of_pos_right _ ha.1) haAvail.le) haCl
    have hFC := hF.2.1.continuousOn.continuousAt (hD.mem_nhds haD)
    rw [nhdsWithin_eq_nhds.2 (hD.mem_nhds haD)] at haLim
    exact ⟨haD,(hL.2.2.2.2 a ha.2).trans (tendsto_nhds_unique haLim hFC)⟩
  · intro a ha hH
    have haAvail : ((t₀+a:ℝ≥0):ℝ≥0∞)<ζ₂ :=
      (ENNReal.coe_le_coe.2 (add_le_add_left ha.2 _)).trans_lt hv
    obtain ⟨haCl,haLim⟩ := hg₂ a haAvail
    have haD := Supp10.mem_activeDomain_of_notMem hc₁ hc₂ hH
      (hNoReturn.2 (t₀+a) (lt_add_of_pos_right _ ha.1) haAvail.le) haCl
    have hFC := hF.2.1.continuousOn.continuousAt (hD.mem_nhds haD)
    rw [nhdsWithin_eq_nhds.2 (hD.mem_nhds haD)] at haLim
    exact ⟨haD,(hR.2.2.2.2 a ha.2).trans (tendsto_nhds_unique haLim hFC)⟩

/-- A local physical flattening transported through the active chart
is a genuine continuous injective chart and maps every smaller open
ball to a neighborhood. -/
theorem flattening_active_chart {D : Set ℂ} {F : ℂ→ℂ} {p : ℂ}
    (hD : IsOpen D) (hF : IsActiveChart D p F)
    (f : Flattening) (h0 : f.F.symm 0∈D) :
    ∃ R>0,let E := F∘f.F.symm
      ContinuousOn E (ball 0 R) ∧ InjOn E (ball 0 R) ∧
      (∀ r,0<r→r≤R→E '' ball 0 r∈𝓝 (E 0)) := by
  obtain ⟨R,hR,hMap⟩ := Metric.isOpen_iff.1 (hD.preimage f.F.symm.continuous) 0 h0
  let E := F∘f.F.symm
  refine ⟨R,hR,hF.2.1.continuousOn.comp f.F.symm.continuous.continuousOn hMap,
    hF.1.injOn.comp f.F.symm.injective.injOn hMap,?_⟩
  intro r hr hrR
  have hImage : E '' ball 0 r=F '' (f.F.symm '' ball 0 r) := image_image.symm
  rw [hImage]
  apply (QuantumZipper.CA.isOpen_image_of_injOn hD hF.2.1 hF.1.injOn
    (f.F.symm.isOpenMap _ isOpen_ball) ?_).mem_nhds
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_ball_self hr))
  · rintro _ ⟨z,hz,rfl⟩
    exact hMap (ball_subset_ball hrR hz)

end IGBlueprint.Lib.N27_5CrossingTails

#print axioms IGBlueprint.Lib.N27_5CrossingTails.ordered_actual_tails
#print axioms IGBlueprint.Lib.N27_5CrossingTails.flattening_active_chart
