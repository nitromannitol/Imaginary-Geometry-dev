import IGBlueprint.Lib.N42_1ActiveKernelClose

/-! Separate the last conditional-law step from construction of the
regular driver and announcing sequence. The finite event is read from
the closed record, including when the announced life is a natural end. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw
open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

theorem given_on_finite_record {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ} (hq : 0<q) (w : Word)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {R : Ω→Event} (hR : Measurable[G] R)
    {σ : Ω→ℝ≥0∞} (hσ : ∀ᵐ ω∂P,(stage (R ω)).life=σ ω)
    {Y A : Ω→HField} (hY : @Measurable Ω HField mΩ _ Y)
    (C : Ω→BoundaryWord)
    (hgeom : ∀ᵐ ω∂P,σ ω≠⊤→(wordRead w (R ω)).ordered ∧ Y ω=A ω ∧
      EqOn ((wordRead w (R ω)).mean q) (C ω).mean H)
    (hχ : ∀ φ : HTest,∀ᵐ ω∂P,σ ω≠⊤→
      P[fun ω'=>Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω=gaussCF (C ω) φ) :
    letI := mΩ
    Given (P.restrict {ω | σ ω≠⊤}) R A (fun e=>(wordRead w e).field q) := by
  letI := mΩ
  let S := {ω | (stage (R ω)).life≠⊤}
  have hS : MeasurableSet[observed R] S :=
    ((PathMeasurable.measurable_life.comp measurable_stage).comp (comap_measurable R))
      (measurableSet_singleton ⊤).compl
  have hSA : S=ᵐ[P] {ω | σ ω≠⊤} := hσ.mono fun ω he=>by
    change ((stage (R ω)).life≠⊤)=(σ ω≠⊤)
    rw [he]
  have hgeo' : ∀ᵐ ω∂P,ω∈S→(wordRead w (R ω)).ordered ∧ Y ω=A ω ∧
      EqOn ((wordRead w (R ω)).mean q) (C ω).mean H := by
    filter_upwards [hgeom,hσ] with ω hg he hs
    exact hg (he ▸ hs)
  have hχ' (φ : HTest) : ∀ᵐ ω∂P,ω∈S→
      P[fun ω'=>Complex.exp (Complex.I*(Y ω' φ:ℂ))|G] ω=gaussCF (C ω) φ := by
    filter_upwards [hχ φ,hσ] with ω hc he hs
    exact hc (he ▸ hs)
  rw [←Measure.restrict_congr_set hSA]
  exact given_closed_active_character hq w hG hR hS hY C hgeo' hχ'

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.given_on_finite_record
