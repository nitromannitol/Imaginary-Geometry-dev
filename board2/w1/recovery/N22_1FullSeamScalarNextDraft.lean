import IGBlueprint.Lib.N22_1SeamScalar
import IGBlueprint.Lib.N22_1GivenSigmaPush
import IGBlueprint.Lib.N22_1RetainedSeam
import IGBlueprint.Lib.N22_1SeamDensityRead

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Push a conditional measure-valued reader through an exact measurable sample map. -/
theorem given_function_push {Ω Z H Y : Type}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace H] [MeasurableSpace Y]
    {P : Measure Ω} {I : Ω→Z} (hI : Measurable I)
    {R : Z→H} {F : Z→Y} (hR : Measurable R) (hF : Measurable F)
    {K : H→Measure Y} (hK : Measurable K) (hProb : ∀ x,IsProbabilityMeasure (K x))
    (h : Given P (R∘I) (F∘I) K) : Given (P.map I) R F K := by
  refine ⟨hR.aemeasurable,hF.aemeasurable,hK.aemeasurable,ae_of_all _ hProb,?_⟩
  intro A B hA hB
  have hm : MeasurableSet {z : Z|R z∈A ∧ F z∈B} := (hR hA).inter (hF hB)
  rw [Measure.map_apply hI hm]
  have hh := h.2.2.2.2 A B hA hB
  change P (I ⁻¹' {z | R z∈A ∧ F z∈B})=∫⁻ ω in R ⁻¹' A,((fun a=>K a B)∘R) ω ∂P.map I
  rw [setLIntegral_map (hR hA) ((Measure.measurable_coe hB).comp (hK.comp hR)) hI]
  exact hh

/-- The exact four scalar comparisons identify both the baseline density
on the retained field and the conditional seam tilt on that field. -/
theorem full_seam_scalar {A X Y : Window} (hXA : X≤A) (hYA : Y≤A)
    {μ : Measure (Fld X)} {ν : Measure (Fld Y)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {W P WK PK : Measure (Fld A)} [SigmaFinite W] [SigmaFinite P]
    (hPW : Equivalent P W)
    (H : Fld A→Fld X×Fld Y)
    (hH : H=fun f=>(restrictDist X f,restrictDist Y f))
    (hW : Equivalent (W.map H) (μ.prod ν)) (hP : Equivalent (P.map H) (μ.prod ν))
    (hWK : Equivalent (WK.map H) (μ.prod ν)) (hPK : Equivalent (PK.map H) (μ.prod ν))
    [SigmaFinite (W.map H)]
    [SigmaFinite (W.map (restrictDist X))] [SigmaFinite (P.map (restrictDist X))]
    [SigmaFinite (W.map (restrictDist Y))] [SigmaFinite (P.map (restrictDist Y))]
    [SigmaFinite (WK.map (restrictDist X))] [SigmaFinite (PK.map (restrictDist X))]
    [SigmaFinite (WK.map (restrictDist Y))] [SigmaFinite (PK.map (restrictDist Y))]
    (hInside : ∀ φ : Test A,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given W (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v) ∧
      Given P (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v))
    (hInsideK : ∀ φ : Test A,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given WK (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v) ∧
      Given PK (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v))
    (hOutside : ∀ φ : Test Y,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given W (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v) ∧
      Given WK (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v))
    (hOutsideK : ∀ φ : Test Y,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v) ∧
      Given PK (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v)) :
    let d := ((P.map (restrictDist Y)).rnDeriv (W.map (restrictDist Y)))∘restrictDist Y
    P.rnDeriv W=ᵐ[W] d ∧ ∃ c : ℝ,0<c ∧ WK.withDensity d=ENNReal.ofReal c • PK := by
  intro d
  have hHm : Measurable H := hH ▸ (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  have hX : Prod.fst∘H=restrictDist X := by rw [hH];rfl
  have hY : Prod.snd∘H=restrictDist Y := by rw [hH];rfl
  have hmapX (M : Measure (Fld A)) : (M.map H).map Prod.fst=M.map (restrictDist X) := by
    rw [Measure.map_map measurable_fst hHm,hX]
  have hmapY (M : Measure (Fld A)) : (M.map H).map Prod.snd=M.map (restrictDist Y) := by
    rw [Measure.map_map measurable_snd hHm,hY]
  have hEq : Equivalent (W.map (restrictDist Y)) (P.map (restrictDist Y)) :=
    ⟨hPW.2.map (measurable_restrictDist Y),hPW.1.map (measurable_restrictDist Y)⟩
  have hEqK : Equivalent (WK.map (restrictDist Y)) (PK.map (restrictDist Y)) := by
    rw [←hmapY,←hmapY]
    exact ⟨(hWK.1.trans hPK.2).map measurable_snd,(hPK.1.trans hWK.2).map measurable_snd⟩
  obtain ⟨K,hK,hKW,hKP⟩ := exists_common_field_given (measurable_restrictDist Y) (measurable_restrictDist Y)
    hEq measurable_id measurable_id (fun c=>hInside (comb A c))
  obtain ⟨L,hL,hLWK,hLPK⟩ := exists_common_field_given (measurable_restrictDist Y) (measurable_restrictDist Y)
    hEqK measurable_id measurable_id (fun c=>hInsideK (comb A c))
  letI := hK
  letI := hL
  have hRN := retained_rnDeriv_of_shared_collar (measurable_restrictDist Y) K hKW hKP hPW
  refine ⟨hRN,?_⟩
  haveI : SigmaFinite ((W.map H).map Prod.fst) := by rw [hmapX]; infer_instance
  haveI : SigmaFinite ((P.map H).map Prod.fst) := by rw [hmapX]; infer_instance
  haveI : SigmaFinite ((WK.map H).map Prod.fst) := by rw [hmapX]; infer_instance
  haveI : SigmaFinite ((PK.map H).map Prod.fst) := by rw [hmapX]; infer_instance
  haveI : SigmaFinite ((W.map H).map Prod.snd) := by rw [hmapY]; infer_instance
  haveI : SigmaFinite ((P.map H).map Prod.snd) := by rw [hmapY]; infer_instance
  haveI : SigmaFinite ((WK.map H).map Prod.snd) := by rw [hmapY]; infer_instance
  haveI : SigmaFinite ((PK.map H).map Prod.snd) := by rw [hmapY]; infer_instance
  have pushIn {M N : Measure (Fld A)} [SigmaFinite (M.map (restrictDist Y))]
      [SigmaFinite (N.map (restrictDist Y))]
      (h : ∀ φ : Test A,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
        Given M (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v) ∧
        Given N (restrictDist Y) (fun f=>f φ) (fun y=>gaussianReal (r y) v)) :
      ∀ c : CoordJ,∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
        Given (M.map H) Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v) ∧
        Given (N.map H) Prod.snd (fun z=>z.1 (comb X c)) (fun y=>gaussianReal (r y) v) := by
    intro c
    obtain ⟨r,v,hr,hM,hN⟩ := h (testIncl X A (comb X c))
    have he : (fun z : Fld X×Fld Y=>z.1 (comb X c))∘H=fun f=>f (testIncl X A (comb X c)) := by
      rw [hH];funext f;exact restrictDist_apply _ _ _
    letI : SigmaFinite (M.map (Prod.snd∘H)) := hY.symm ▸ inferInstance
    letI : SigmaFinite (N.map (Prod.snd∘H)) := hY.symm ▸ inferInstance
    exact ⟨r,v,hr,given_function_push hHm measurable_snd ((measurable_distOn_apply _).comp measurable_fst)
      (measurable_gaussianReal.comp (hr.prodMk measurable_const)) (fun _=>inferInstance) (by rwa [hY,he]),given_function_push hHm measurable_snd ((measurable_distOn_apply _).comp measurable_fst)
      (measurable_gaussianReal.comp (hr.prodMk measurable_const)) (fun _=>inferInstance) (by rwa [hY,he])⟩
  have pushOut {M N : Measure (Fld A)} [SigmaFinite (M.map (restrictDist X))]
      [SigmaFinite (N.map (restrictDist X))]
      (h : ∀ φ : Test Y,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
        Given M (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v) ∧
        Given N (restrictDist X) (fun f=>restrictDist Y f φ) (fun y=>gaussianReal (r y) v)) :
      ∀ c : CoordJ,∃ r : Fld X→ℝ,∃ v : ℝ≥0,Measurable r ∧
        Given (M.map H) Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v) ∧
        Given (N.map H) Prod.fst (fun z=>z.2 (comb Y c)) (fun y=>gaussianReal (r y) v) := by
    intro c
    obtain ⟨r,v,hr,hM,hN⟩ := h (comb Y c)
    have he : (fun z : Fld X×Fld Y=>z.2 (comb Y c))∘H=fun f=>restrictDist Y f (comb Y c) := by rw [hH];rfl
    letI : SigmaFinite (M.map (Prod.fst∘H)) := hX.symm ▸ inferInstance
    letI : SigmaFinite (N.map (Prod.fst∘H)) := hX.symm ▸ inferInstance
    exact ⟨r,v,hr,given_function_push hHm measurable_fst ((measurable_distOn_apply _).comp measurable_snd)
      (measurable_gaussianReal.comp (hr.prodMk measurable_const)) (fun _=>inferInstance) (by rwa [hX,he]),given_function_push hHm measurable_fst ((measurable_distOn_apply _).comp measurable_snd)
      (measurable_gaussianReal.comp (hr.prodMk measurable_const)) (fun _=>inferInstance) (by rwa [hX,he])⟩
  obtain ⟨c,hc,hSeam⟩ := seam_weight_of_scalar_readers hW hP hWK hPK (pushIn hInside)
    (pushIn hInsideK) (pushOut hOutside) (pushOut hOutsideK)
  have hObs := congrArg (fun R : Measure (Fld X×Fld Y)=>R.map Prod.snd) hSeam
  rw [map_withDensity_read measurable_snd (Measure.measurable_rnDeriv _ _),
    Measure.map_smul _ measurable_snd.aemeasurable,hmapY,hmapY,hmapY,hmapY] at hObs
  exact ⟨c,hc,seam_retained_weight (measurable_restrictDist Y) L hLWK hLPK
    (Measure.measurable_rnDeriv _ _) _ hObs⟩

end IGBlueprint.Lib.N22_1
