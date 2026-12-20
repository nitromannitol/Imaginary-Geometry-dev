import IGBlueprint.Lib.N3_2UnionHolders
import InteractingSLE.Spec.Sec7.Lemma71GLoc
import InteractingSLE.Spec.Supplement.SBLuMeas
import InteractingSLE.Spec.Supplement.LP2Loc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE InteractingSLE.Sec7 InteractingSLE.Restart
open InteractingSLE.LocalSets InteractingSLE.Supp9B LQGMetric QuantumZipper

/-- A complete infinite-lifetime actual flow line admits a continuous,
field-determined version with full entrance-history locality. This is the
input for the sequential exploration stopping rule in Lemma 6.2. -/
theorem actual_complete_entrance_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℝ} (hk : flowing k) {D : Steps} (hD : D.valid)
    {f : Ω → HField} (hG : IsGFFWithBoundaryData P f D.value D.changes)
    {x θ : ℝ} {L : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hL : IsFlowLine k D.value D.changes x θ P f L ζ) (hTop : ∀ᵐ ω ∂P,ζ ω=⊤)
    {u₀ : ℂ → ℝ} (hu₀ : IsBoundedHarmonicExtension D.value D.changes u₀) :
    ∃ R : Ω → ℝ≥0 → ℂ,(∀ ω,Continuous (R ω)) ∧ (∀ ω,R ω 0=x) ∧
      (∀ t,Measurable (fun ω=>R ω t)) ∧ (∀ᵐ ω ∂P,R ω=L ω) ∧
      (∀ t : ℝ≥0,∃ F : HField→ℂ,Measurable F ∧ (fun ω=>R ω t)=ᵐ[P] F ∘ WholeField.centredField f u₀) ∧
      Sec6.IsEntranceHistoryLocal R (WholeField.centredField f u₀) P := by
  classical
  obtain ⟨L',hm,ha⟩ := Theorem14.SB.LuM.exists_frozen_version_of_isFlowLine hL
  obtain ⟨Lc,_,_,h0,_,hc,_,_⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ 0
  have hgood : ∀ᵐ ω ∂P,Continuous (L' ω) ∧ L' ω 0=x ∧ L' ω=L ω := by
    filter_upwards [ha,hTop,hc] with ω hω ht hcap
    have he : L' ω=L ω := funext fun t=>hω.2 t (by rw [ht]; exact le_top)
    refine ⟨hω.1,?_,he⟩
    rw [he,←h0 ω,hcap 0]
    simp [capTime]
  obtain ⟨A,hAm,hAc,hAg⟩ := LP.LP2.exists_measurableSet_subset_of_ae hgood
  let R : Ω→ℝ≥0→ℂ := fun ω t=>if ω∈A then L' ω t else x
  have hRc (ω : Ω) : Continuous (R ω) := by
    by_cases h : ω∈A
    · simpa [R,h] using (hAg ω h).1
    · simpa [R,h] using (continuous_const : Continuous (fun _ : ℝ≥0=>(x:ℂ)))
  have hR0 (ω : Ω) : R ω 0=x := by
    by_cases h : ω∈A
    · simpa [R,h] using (hAg ω h).2.1
    · simp [R,h]
  have hRm (t : ℝ≥0) : Measurable (fun ω=>R ω t) := Measurable.ite hAm (hm t) measurable_const
  have hRa : ∀ᵐ ω ∂P,R ω=L ω := by
    have hAae : ∀ᵐ ω ∂P,ω∈A := ae_iff.2 hAc
    filter_upwards [hAae] with ω hω
    simpa [R,hω] using (hAg ω hω).2.2
  refine ⟨R,hRc,hR0,hRm,hRa,?_,?_⟩
  · intro t
    obtain ⟨Lc,_,_,_,_,ha,hd,_⟩ := exists_capped_version AuditFix.ContactInputs.lemma75 hk.1 hk.2 hD hG hL u₀ t
    obtain ⟨F,hFm,hF⟩ := hd t
    refine ⟨F,hFm,?_⟩
    filter_upwards [hRa,ha,hTop,hF] with ω hR hL ht he
    rw [Function.comp_apply,←he,hL t,hR,capTime_of_le]
    rw [ht,top_inf_eq]
  · apply Lemma71G.isEntranceHistoryLocal_of_capAt (WholeField.measurable_centredField hG.1 u₀) hRc hRm
    · intro ω hω
      have he : (R ω 0).im=0 := by rw [hR0]; simp
      change 0<(R ω 0).im at hω
      linarith
    · intro n
      apply (WholeField.retainedRangeEntranceStatement k hk.1 hk.2 D.value D.changes hD x θ P f hG L ζ hL u₀ hu₀ n
        (fun ω=>Lemma71G.capAt (R ω) n) (fun ω=>Lemma71G.continuous_capAt (hRc ω) n) (fun t=>hRm _ ) ?_).isEntranceHistoryLocal
      filter_upwards [hRa,hTop] with ω he ht t
      simp [Lemma71G.capAt,capTime,he,ht]

end IGBlueprint.Lib.N3_2
