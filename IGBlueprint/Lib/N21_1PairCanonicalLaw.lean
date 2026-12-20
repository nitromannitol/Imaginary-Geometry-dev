import IGBlueprint.Lib.N21_1PairCanonicalRead
import IGBlueprint.Lib.N21_1PairCodeDriver
import IGBlueprint.Lib.N21_1PairStrongRecovery

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Assembly (PCode enc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

/-- Every existing frozen radial law has a realization on the same
canonical Brownian code probability space, adapted to its completed
stopped-input filtration. -/
theorem exists_canonical_radial_law {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω)) :
    let μB := P.map (fun ω => enc (B · ω))
    ∃ R : PCode → Radial, Measurable R ∧
      Adapted (IGBlueprint.Lib.RMk.hullFilt codeFiltration μB) (fun t c => (R c).past t) ∧
      (∀ᵐ c ∂μB, (R c).solves q μ a (codeNoise · c)) ∧ μB.map R=P.map X := by
  let b (ω : Ω) := enc (B · ω)
  let μB := P.map b
  have hb : Measurable b := IGBlueprint.Lib.OneStrong.measurable_enc.comp
    (Measurable.of_eval fun t => (hB.2.1 t).mono (F.le t) le_rfl)
  letI : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  obtain ⟨g,hg,hread,hpast⟩ := exists_canonical_radial_read hq hB hBc hB0 hX hXm hs
  let R (c : PCode) := decodeRadial (g c)
  have hRm : Measurable R := measurable_decodeRadial.comp hg
  have hXc := hs.mono fun ω hω => show Continuous (X ω).W ∧ ∀ i, Continuous ((X ω).V i) from ⟨hω.1.1,hω.1.2.1⟩
  have hXread : ∀ᵐ ω ∂P, R (b ω)=X ω := by
    filter_upwards [hread,hXc] with ω h hcont
    change g (b ω)=encodeRadial (X ω) at h
    change decodeRadial (g (b ω))=X ω
    rw [h,decodeRadial_encode hcont]
  have hB0ae : ∀ᵐ c ∂μB, decodeAngle c 0=0 :=
    (ae_map_iff hb.aemeasurable (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_decodeAngle) measurable_const)).2
      (ae_of_all _ fun ω => by simp [b,decodeAngle_enc (hBc ω),hB0 ω])
  have hsol : ∀ᵐ c ∂μB, codeSolves q μ a (c,g c) := by
    have hmeas : MeasurableSet {c : PCode | codeSolves q μ a (c,g c)} :=
      (measurable_id.prodMk hg) (measurableSet_setOfPred.2 (measurable_codeSolves q μ a))
    apply (ae_map_iff hb.aemeasurable hmeas).2
    filter_upwards [hs,hread,hXc] with ω hω he hc
    apply codeSolves_iff.2
    simpa only [b,he,decodeRadial_encode hc,decodeAngle_enc (hBc ω)] using hω
  have hsol' : ∀ᵐ c ∂μB, (R c).solves q μ a (codeNoise · c) := by
    filter_upwards [hsol,hB0ae] with c h hc
    have hnoise : (codeNoise · c)=decodeAngle c := by funext t; simp [codeNoise,hc]
    rw [hnoise]; exact codeSolves_iff.1 h
  have hLaw : μB.map R=P.map X := by
    rw [Measure.map_map hRm hb]
    exact Measure.map_congr hXread
  refine ⟨R,hRm,?_,hsol',hLaw⟩
  intro t S hS
  obtain ⟨f,hf,he⟩ := hpast t
  have ha : Measurable[codeFiltration t] (fun c => decodePast (f (stopAngleCode t c))) :=
    (measurable_decodePast.comp hf).comp (show Measurable[codeFiltration t] (stopAngleCode t) from Measurable.of_comap_le le_rfl)
  have hRm' : Measurable (fun c => (R c).past t) := by
    have hh : (fun c => (R c).past t)=decodePast ∘ stopRadialCode t ∘ g :=
      funext fun c => past_of_stopRadialCode (g c) t
    rw [hh]; exact measurable_decodePast.comp ((measurable_stopRadialCode t).comp hg)
  refine MeasurableSpace.measurableSet_inf.2 ⟨hRm' hS,⟨_,ha hS,?_⟩⟩
  filter_upwards [he] with c hc
  change ((R c).past t ∈ S) = (decodePast (f (stopAngleCode t c)) ∈ S)
  have hh : (R c).past t=decodePast (f (stopAngleCode t c)) := by
    change (decodeRadial (g c)).past t=_
    rw [past_of_stopRadialCode (g c) t]
    change decodePast (stopRadialCode t (g c))=_
    rw [hc]
  rw [hh]

/-- There is at most one radial law for a frozen word. Existing laws
are read on the common canonical Brownian path law and compared by
the full same-Brownian pathwise uniqueness result. -/
theorem radialLaw_unique_of_continuous {Ω' : Type} [mΩ' : MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {F' : Filtration ℝ≥0 mΩ'}
    {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {B : ℝ≥0 → Ω → ℝ} {X : Ω → Radial} {B' : ℝ≥0 → Ω' → ℝ} {X' : Ω' → Radial}
    (hB : IsFilteredBrownianReal F B P) (hBc : ∀ ω, Continuous (B · ω)) (hB0 : ∀ ω, B 0 ω=0)
    (hX : Adapted F (fun t ω => (X ω).past t)) (hXm : Measurable X)
    (hs : ∀ᵐ ω ∂P, (X ω).solves q μ a (B · ω))
    (hB' : IsFilteredBrownianReal F' B' P') (hBc' : ∀ ω, Continuous (B' · ω)) (hB0' : ∀ ω, B' 0 ω=0)
    (hX' : Adapted F' (fun t ω => (X' ω).past t)) (hXm' : Measurable X')
    (hs' : ∀ᵐ ω ∂P', (X' ω).solves q μ a (B' · ω)) :
    P.map X=P'.map X' := by
  let b (ω : Ω) := enc (B · ω)
  let b' (ω : Ω') := enc (B' · ω)
  let μB := P.map b
  have he : P'.map b'=μB := brownianCodeLaw_eq hB'.1 hB.1
    (fun t => (hB'.2.1 t).mono (F'.le t) le_rfl) (fun t => (hB.2.1 t).mono (F.le t) le_rfl) hBc' hBc
  letI : IsProbabilityMeasure μB := by dsimp [μB]; infer_instance
  obtain ⟨R,hRm,hRa,hsol,hLaw⟩ := exists_canonical_radial_law hq hB hBc hB0 hX hXm hs
  have hExists := exists_canonical_radial_law hq hB' hBc' hB0' hX' hXm' hs'
  change ∃ R : PCode → Radial, Measurable R ∧ Adapted (IGBlueprint.Lib.RMk.hullFilt codeFiltration (P'.map b')) (fun t c => (R c).past t) ∧
    (∀ᵐ c ∂P'.map b', (R c).solves q μ a (codeNoise · c)) ∧ (P'.map b').map R=P'.map X' at hExists
  rw [he] at hExists
  obtain ⟨S,hSm,hSa,hsol',hLaw'⟩ := hExists
  have h := filteredBrownian_hull (codeNoise_isFilteredBrownian hB hBc hB0)
  have hEq := radial_pathwise_same_brownian hq h continuous_codeNoise codeNoise_zero hRa hSa hsol hsol'
    (hullFilt_initial_null codeFiltration)
  exact hLaw.symm.trans ((Measure.map_congr hEq).trans hLaw')

/-- At most one law satisfies the exact frozen arbitrary-word radial
equation, including experiments with exceptional Brownian versions. -/
theorem radialLaw_unique {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    {ν ν' : Measure Radial} (h : RadialLaw q μ a ν) (h' : RadialLaw q μ a ν') :
    ν=ν' := by
  obtain ⟨e,F,X,B,hs,hLaw⟩ := h
  obtain ⟨e',F',X',B',hs',hLaw'⟩ := h'
  letI : IsProbabilityMeasure e.law := hs.1
  letI : IsProbabilityMeasure e'.law := hs'.1
  obtain ⟨C,hm,hc,h0,hC,he⟩ := QuantumZipper.RS.exists_good_version0 hs.2.2.1.1
  obtain ⟨C',hm',hc',h0',hC',he'⟩ := QuantumZipper.RS.exists_good_version0 hs'.2.2.1.1
  have hBC := filteredBrownian_hull_version hs.2.2.1 hC hm he
  have hBC' := filteredBrownian_hull_version hs'.2.2.1 hC' hm' he'
  have hsol : ∀ᵐ ω ∂e.law, (X ω).solves q μ a (C · ω) := by
    filter_upwards [hs.2.2.2.2,he] with ω hω hEq
    rw [show (C · ω)=(B · ω) from funext hEq]
    exact hω
  have hsol' : ∀ᵐ ω ∂e'.law, (X' ω).solves q μ a (C' · ω) := by
    filter_upwards [hs'.2.2.2.2,he'] with ω hω hEq
    rw [show (C' · ω)=(B' · ω) from funext hEq]
    exact hω
  rw [← hLaw.2,← hLaw'.2]
  exact radialLaw_unique_of_continuous hq hBC hc h0
    (fun t => (hs.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F e.law t) le_rfl)
    hs.2.1 hsol hBC' hc' h0'
    (fun t => (hs'.2.2.2.1 t).mono (IGBlueprint.Lib.RMk.le_hullFilt F' e'.law t) le_rfl)
    hs'.2.1 hsol'

theorem existsUnique_radialLaw_of_exists {q μ : ℝ} (hq : 0 < q) {a : CircleWord}
    (h : ∃ ν, RadialLaw q μ a ν) : ∃! ν, RadialLaw q μ a ν := by
  obtain ⟨ν,hν⟩ := h
  exact ⟨ν,hν,fun ν' hν' => radialLaw_unique hq hν' hν⟩

end IGBlueprint.Lib.N21_1Pair
