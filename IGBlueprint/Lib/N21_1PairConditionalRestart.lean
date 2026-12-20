import IGBlueprint.Lib.N21_1PairRecordCode
import IGBlueprint.Lib.N21_1PairRest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart QuantumZipper.StrongMarkov

theorem given_smul {Ω C O : Type} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace O]
    {P : Measure Ω} {H : Ω → C} {Y : Ω → O} {K : C → Measure O} (h : Given P H Y K)
    (c : ℝ≥0∞) : Given (c • P) H Y K := by
  have hm : (c • P).map H=c • P.map H := Measure.map_smul c h.1
  refine ⟨h.1.mono_ac Measure.smul_absolutelyContinuous,h.2.1.mono_ac Measure.smul_absolutelyContinuous,
    hm ▸ h.2.2.1.mono_ac Measure.smul_absolutelyContinuous,
    hm ▸ h.2.2.2.1.filter_mono Measure.smul_absolutelyContinuous.ae_le,fun A B hA hB => ?_⟩
  rw [Measure.smul_apply,Measure.restrict_smul,lintegral_smul_measure,h.2.2.2.2 A B hA hB]

/-- Conditional restart of every labelled radial equation at an
arbitrary finite stopping observation, on its live restricted law. -/
theorem given_radial_atStop {Ω : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω))
    {X : Ω → Radial} (hXm : Measurable X) (hXa : Adapted F (fun t ω => (X ω).past t))
    (hXc : ∀ ω, Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i))
    (hX : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω))
    {T : Ω → ℝ≥0} (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) :
    let ν := P.restrict {ω | (T ω:ℝ≥0∞) < (X ω).life}
    Given ν (fun ω => (X ω).record a (T ω)) (fun ω => (X ω).rest (T ω))
      (fun r => radial q μ r.2.2) := by
  let E : Set Ω := {ω | (T ω:ℝ≥0∞)<(X ω).life}
  change Given (P.restrict E) _ _ _
  by_cases hE : P E=0
  · rw [Measure.restrict_eq_zero.2 hE]
    exact ⟨aemeasurable_zero_measure,aemeasurable_zero_measure,by simp,by simp,by simp⟩
  let G := restartFiltration F T hT
  have hEm0 : MeasurableSet[G 0] E := measurable_live_atStop hT hXa
  have hEm : MeasurableSet E := G.le 0 _ hEm0
  let Q := P[|E]
  have hEmT : MeasurableSet[hT.measurableSpace] E := by
    change MeasurableSet[restartFiltration F T hT 0] E at hEm0
    rwa [restartFiltration_zero] at hEm0
  have hB' : IsFilteredBrownianReal G (smShift B T) Q :=
    isFilteredBrownianReal_restart_cond hB hBc hT hEmT hE
  letI : IsProbabilityMeasure Q := hB'.isProbabilityMeasure'
  have hB'c (ω : Ω) : Continuous (smShift B T · ω) :=
    ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hB'₀ (ω : Ω) : smShift B T 0 ω=0 := by simp [smShift]
  let H (ω : Ω) := (X ω).record a (T ω)
  have hH0 : Measurable[G 0] H := measurable_record_atStop hT hXa hXc a
  have hHm : Measurable H := hH0.mono (G.le 0) le_rfl
  have hDec (ω : Ω) : decodeRecordCode a (recordCode (H ω))=H ω := decodeRecordCode_record (hXc ω) _
  let C := recordCode ∘ H
  have hC0 : Measurable[G 0] C := measurable_recordCode.comp hH0
  have hTm : Measurable T := measurable_of_isStoppingTime hT
  let 𝓔 := observed C
  letI : MeasurableSpace Ω := mΩ
  have h𝓔 : 𝓔 ≤ G 0 := hC0.comap_le
  let z (ω : Ω) := radialRawState a (decodeRadial (C ω).2) (C ω).1
  have hzm : Measurable[𝓔] z := (measurable_radialRecord_cutState a).comp (Measurable.of_comap_le le_rfl)
  have hz (ω : Ω) : rawStateWord a (z ω)=(H ω).2.2 := by
    rw [rawStateWord_radialRawState]
    exact congrArg (fun r : IGBlueprint.Lib.RMk.Rec => r.2.2) (hDec ω)
  let Y (ω : Ω) := (X ω).rest (T ω)
  have hYa : Adapted G (fun t ω => (Y ω).past t) := adapted_radial_rest_atStop hT hXa hXc
  have hYc (ω : Ω) : Continuous (Y ω).W ∧ ∀ i,Continuous ((Y ω).V i) :=
    ⟨(hXc ω).1.comp (continuous_const.add continuous_id),fun i => ((hXc ω).2 i).comp (continuous_const.add continuous_id)⟩
  obtain ⟨hYw,hYv⟩ := radial_adapted_coordinates hYa
  have hYm : Measurable Y := measurable_radial_of_frozen_coordinates
    (fun t => (hYw t).mono (G.le t) le_rfl) (fun i t => (hYv i t).mono (G.le t) le_rfl)
    ((IGBlueprint.Lib.OneUnique.measurable_life.comp hXm).sub (measurable_coe_nnreal_ennreal.comp hTm)) hYc
  have hQA : Q ≪ P := Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have hQE : ∀ᵐ ω ∂Q, ω∈E := by
    apply (ae_restrict_mem hEm).filter_mono
    exact Measure.smul_absolutelyContinuous.ae_le
  have hY : ∀ᵐ ω ∂Q, (Y ω).solves q μ (rawStateWord a (z ω)) (smShift B T · ω) := by
    filter_upwards [hX.filter_mono hQA.ae_le,hQE] with ω hw he
    rw [hz]
    exact radial_rest_solves hw (show (T ω:ℝ≥0∞) ≤ (X ω).life from he.le)
  have hL : ∀ᵐ ω ∂Q,RadialLaw q μ (H ω).2.2 ((condExpKernel Q (observed C) ω).map Y) := by
    have h := ae_radialLaw_condExpKernel h𝓔 hzm hB' hB'c hB'₀ hYm hYa hYc hY
    filter_upwards [h] with ω hω
    simpa only [hz] using hω
  have hGiven := given_radial_of_condExpKernel hq a hHm hDec hYm hL
  have hEq : (P E) • Q=P.restrict E := by
    change (P E) • ((P E)⁻¹ • P.restrict E)=P.restrict E
    rw [smul_smul,ENNReal.mul_inv_cancel hE (measure_ne_top P E),one_smul]
  rw [← hEq]
  exact given_smul hGiven (P E)

end IGBlueprint.Lib.N21_1Pair
