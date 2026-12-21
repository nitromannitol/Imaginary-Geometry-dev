import IGBlueprint.Lib.N42_1ActiveWordRead

/-! Convert the closed active characteristic identity and the actual
geometry at the retained record to the exact conditional word law. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

/-- The actual ordered word determines the restarted kernel on the
retained branch. The announced sigma-field may be larger than the
record, and the characteristic equality descends to that record. -/
theorem given_closed_active_character {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq : 0<q) (w : Word)
    {G : MeasurableSpace Ω} (hGm : G ≤ mΩ) {R : Ω→Event} (hR : Measurable[G] R)
    {S : Set Ω} (hS : MeasurableSet[observed R] S)
    {Y A : Ω→HField} (hY : @Measurable Ω HField mΩ _ Y) (C : Ω→BoundaryWord)
    (hgeom : ∀ᵐ ω∂P,ω∈S→(wordRead w (R ω)).ordered ∧ Y ω=A ω ∧
      EqOn ((wordRead w (R ω)).mean q) (C ω).mean H)
    (hchar : ∀ φ : HTest,∀ᵐ ω∂P,ω∈S→
      P[fun ω'=>Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω=gaussCF (C ω) φ) :
    letI := mΩ
    Given (P.restrict S) R A (fun e=>(wordRead w e).field q) := by
  letI := mΩ
  have hRm : @Measurable Ω Event mΩ _ R := hR.mono hGm le_rfl
  obtain ⟨K,hKm,hKlaw⟩ := exists_word_kernel q hq w
  letI : IsMarkovKernel K := hKm
  have hKactual : ∀ᵐ ω∂P,ω∈S→K (R ω)=(wordRead w (R ω)).field q :=
    hgeom.mono fun ω hg hs=>hKlaw _ (hg hs).1
  have hχ (φ : HTest) : ∀ᵐ ω∂P,ω∈S→
      P[fun ω'=>Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω=
        ∫ g,Complex.exp (Complex.I*(g φ:ℂ))∂K (R ω) := by
    filter_upwards [hchar φ,hgeom,hKactual] with ω hc hg hk hs
    rw [hk hs,word_character q _ _ (hg hs).2.2 φ]
    exact hc hs
  have hGiven := N42_1GivenChar.given_restrict_of_announced_chars hY hGm hR hS K hχ
  have hSm : MeasurableSet S := hRm.comap_le _ hS
  have hYactual : Y=ᵐ[P.restrict S] A := (ae_restrict_iff' hSm).2 (hgeom.mono fun ω hg hs=>(hg hs).2.1)
  have hOr : ∀ᵐ e∂(P.restrict S).map R,(wordRead w e).ordered := by
    apply (ae_map_iff hRm.aemeasurable (measurableSet_ordered_wordRead w)).2
    exact (ae_restrict_iff' hSm).2 (hgeom.mono fun ω hg hs=>(hg hs).1)
  exact N20_0.given_kernel_congr (RMk.given_congr hGiven EventuallyEq.rfl hYactual) (hOr.mono hKlaw)

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.given_closed_active_character
