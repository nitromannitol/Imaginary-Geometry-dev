import IGBlueprint.Lib.N21_1PairConditionalRestart
import IGBlueprint.Lib.N21_1PairCanonicalLaw

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)
open IGBlueprint.Lib.RMk

theorem given_map_of_comp_ae {Ω X A C : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace C] {P : Measure Ω} {R : Ω → X} {H : X → A} {Y : X → C}
    {K : A → Measure C} (hR : Measurable R) (hH : AEMeasurable H (P.map R))
    (hY : AEMeasurable Y (P.map R)) (h : Given P (H ∘ R) (Y ∘ R) K) :
    Given (P.map R) H Y K := by
  let K' := h.2.2.1.mk K
  have hK'm := h.2.2.1.measurable_mk
  have he := h.2.2.1.ae_eq_mk
  have hg := IGBlueprint.Lib.N20_0.given_kernel_congr h he
  have hmap := IGBlueprint.Lib.N20_0.given_map_of_comp hR hH hY hK'm hg
  have hm : (P.map R).map H=P.map (H ∘ R) :=
    hH.map_map_of_aemeasurable hR.aemeasurable
  exact IGBlueprint.Lib.N20_0.given_kernel_congr hmap (hm.symm ▸ he.symm)

theorem isStoppingTime_radial_record {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Radial}
    (hXm : Measurable X) (hXa : Adapted F (fun t ω => (X ω).past t))
    {τ σ : Radial → ℝ≥0} (hτ : RecordStop (P.map X) Radial.past τ)
    (hσ : Measurable σ) (he : τ =ᵐ[P.map X] σ) :
    IsStoppingTime (hullFilt F P) (fun ω => (σ (X ω):WithTop ℝ≥0)) := by
  intro t
  obtain ⟨A,hA,hAe⟩ := hτ.2 t
  obtain ⟨S,hS,rfl⟩ := hA
  refine MeasurableSpace.measurableSet_inf.2 ⟨?_,?_⟩
  · have hm : Measurable (fun ω => σ (X ω)) := hσ.comp hXm
    simpa only [WithTop.coe_le_coe] using measurableSet_le hm measurable_const
  · refine ⟨(fun ω => (X ω).past t) ⁻¹' S,hXa t hS,?_⟩
    filter_upwards [ae_of_ae_map hXm.aemeasurable he,ae_of_ae_map hXm.aemeasurable hAe] with ω hw ha
    change ((σ (X ω):WithTop ℝ≥0) ≤ t) = ((X ω).past t∈S)
    rw [WithTop.coe_le_coe,← hw]
    exact propext ha

/-- A continuous realization of the arbitrary-word law on the
standard Borel Brownian code space. -/
theorem exists_radialCode_experiment {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (ha : a.ordered) (hk : ¬a.killed) :
    ∃ (P : Measure PCode) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace PCode)) (X : PCode → Radial),
      RadialSDE q μ a P F X codeNoise ∧
      (∀ c,Continuous (X c).W ∧ ∀ i,Continuous ((X c).V i)) ∧ P.map X=radial q μ a := by
  obtain ⟨Ω,mΩ,P,hP,B,hB,hBm,hBc,hB0⟩ := IGBlueprint.Lib.OneUnique.exists_goodBM
  letI : IsProbabilityMeasure P := hP
  let F := InteractingSLE.Bessel.natFilt hBm
  have hf : IsFilteredBrownianReal F B P := InteractingSLE.OneForce.isFilteredBrownianReal_natFilt hB hBm
  let Q := P.map (fun ω => enc (B · ω))
  have hQ : IsFilteredBrownianReal codeFiltration codeNoise Q := codeNoise_isFilteredBrownian hf hBc hB0
  letI : IsProbabilityMeasure Q := hQ.isProbabilityMeasure'
  let G := usualAugmentation codeFiltration Q
  letI : G.IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  have hG : IsFilteredBrownianReal G codeNoise Q := Ito.isFilteredBrownianReal_usualAugmentation hQ
  obtain ⟨Y,hY⟩ := exists_radialSDE_live (μ := μ) hq ha hk hG continuous_codeNoise codeNoise_zero
    (fun N hm h0 => Ito.measurableSet_usualAugmentation_of_null hm h0 0)
  let X (c : PCode) := decodeRadial (encodeRadial (Y c))
  have hXm : Measurable X := measurable_decodeRadial.comp (measurable_encodeRadial.comp hY.2.1)
  have hXc (c : PCode) : Continuous (X c).W ∧ ∀ i,Continuous ((X c).V i) := decodeRadial_continuous _
  have he : X =ᵐ[Q] Y := hY.2.2.2.2.mono fun c h => decodeRadial_encode ⟨h.1.1,h.1.2.1⟩
  let G' := hullFilt G Q
  have hXa : Adapted G' (fun t c => (X c).past t) := by
    intro t S hS
    have hmx : Measurable (fun c => (X c).past t) := by
      have heq : (fun c => (X c).past t)=decodePast ∘ stopRadialCode t ∘ encodeRadial ∘ Y :=
        funext fun c => past_of_stopRadialCode (encodeRadial (Y c)) t
      rw [heq]
      exact measurable_decodePast.comp ((measurable_stopRadialCode t).comp (measurable_encodeRadial.comp hY.2.1))
    refine MeasurableSpace.measurableSet_inf.2 ⟨hmx hS,⟨_,hY.2.2.2.1 t hS,?_⟩⟩
    filter_upwards [he] with c hc
    change ((X c).past t∈S)=((Y c).past t∈S)
    rw [hc]
  have hX : RadialSDE q μ a Q G' X codeNoise :=
    ⟨inferInstance,hXm,filteredBrownian_hull hG,hXa,by filter_upwards [he,hY.2.2.2.2] with c hc hs; rwa [hc]⟩
  have hL : RadialLaw q μ a (Q.map X) :=
    ⟨⟨PCode,inferInstance,Q⟩,G',X,codeNoise,hX,hXm.aemeasurable,rfl⟩
  exact ⟨Q,inferInstance,G',X,hX,hXc,radialLaw_unique hq hL (Classical.epsilon_spec ⟨_,hL⟩)⟩

theorem aemeasurable_radial_record_rest {P : Measure Radial} (hc : ∀ᵐ r ∂P,r∈IGBlueprint.Lib.RadTransfer.Cont)
    (a : CircleWord) {τ : Radial → ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun r => r.record a (τ r)) P ∧ AEMeasurable (fun r => r.rest (τ r)) P := by
  have hC := measurable_encodeRadial.prodMk hτ
  refine ⟨((measurable_record_eval a).comp hC).aemeasurable.congr ?_,(measurable_restRadial_eval.comp hC).aemeasurable.congr ?_⟩
  · filter_upwards [hc] with r hr
    change (decodeRadial (encodeRadial r)).record a (τ r)=r.record a (τ r)
    rw [decodeRadial_encode hr]
  · filter_upwards [hc] with r hr
    change (decodeRadial (encodeRadial r)).rest (τ r)=r.rest (τ r)
    rw [decodeRadial_encode hr]

/-- The full conditional-law conjunct of the frozen radial Markov
statement, for every ordered finite word and every record stop. -/
theorem radialMarkov_given_all {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered)
    (τ : Radial → ℝ≥0) (hτ : RecordStop (radial q μ a) Radial.past τ) :
    Given ((radial q μ a).restrict {r | (τ r:ℝ≥0∞)<r.life})
      (fun r => r.record a (τ r)) (fun r => r.rest (τ r)) (fun r => radial q μ r.2.2) := by
  by_cases hk : a.killed
  · exact (radialMarkov_killed hq ha hk τ hτ).2
  obtain ⟨P,hP,F,X,hX,hXc,hL⟩ := exists_radialCode_experiment (μ := μ) hq ha hk
  letI : IsProbabilityMeasure P := hP
  let ν := radial q μ a
  let σ := hτ.1.mk τ
  have hσ : Measurable σ := hτ.1.measurable_mk
  have hτσ : τ =ᵐ[ν] σ := hτ.1.ae_eq_mk
  let T := σ ∘ X
  let G := hullFilt F P
  have hτ' : RecordStop (P.map X) Radial.past τ := hL.symm ▸ hτ
  have hT : IsStoppingTime G (fun c => (T c:WithTop ℝ≥0)) :=
    isStoppingTime_radial_record hX.2.1 hX.2.2.2.1 hτ' hσ (hL.symm ▸ hτσ)
  have hXa : Adapted G (fun t c => (X c).past t) :=
    fun t => (hX.2.2.2.1 t).mono (le_hullFilt F P t) le_rfl
  have hGiven := given_radial_atStop hq (filteredBrownian_hull hX.2.2.1)
    continuous_codeNoise hX.2.1 hXa hXc hX.2.2.2.2 hT
  let S : Set Radial := {r | (σ r:ℝ≥0∞)<r.life}
  have hSm : MeasurableSet S := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hσ) IGBlueprint.Lib.OneUnique.measurable_life
  let Q := P.restrict (X ⁻¹' S)
  have hmap : Q.map X=ν.restrict S := by
    change (P.restrict (X ⁻¹' S)).map X=(radial q μ a).restrict S
    rw [← hL,Measure.restrict_map hX.2.1 hSm]
  have hcont : ∀ᵐ r ∂ν,r∈IGBlueprint.Lib.RadTransfer.Cont := by
    change ∀ᵐ r ∂radial q μ a,r∈IGBlueprint.Lib.RadTransfer.Cont
    rw [← hL]
    exact (ae_map_iff (p := fun r => r∈IGBlueprint.Lib.RadTransfer.Cont) hX.2.1.aemeasurable
      IGBlueprint.Lib.RadTransfer.measurableSet_cont).2 (ae_of_all _ hXc)
  obtain ⟨hHm,hYm⟩ := aemeasurable_radial_record_rest (ae_restrict_of_ae (s := S) hcont) a hσ
  have hG : Given (ν.restrict S) (fun r => r.record a (σ r)) (fun r => r.rest (σ r)) (fun r => radial q μ r.2.2) := by
    rw [← hmap]
    exact given_map_of_comp_ae hX.2.1 (hmap.symm ▸ hHm) (hmap.symm ▸ hYm) hGiven
  have hSe : S =ᵐ[ν] {r | (τ r:ℝ≥0∞)<r.life} := by
    filter_upwards [hτσ] with r hr
    change ((σ r:ℝ≥0∞)<r.life)=((τ r:ℝ≥0∞)<r.life)
    rw [hr]
  rw [← Measure.restrict_congr_set hSe]
  apply given_congr hG
  · filter_upwards [ae_restrict_of_ae (s := S) hτσ] with r hr
    rw [hr]
  · filter_upwards [ae_restrict_of_ae (s := S) hτσ] with r hr
    rw [hr]

end IGBlueprint.Lib.N21_1Pair
