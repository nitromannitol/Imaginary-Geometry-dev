import IGBlueprint.Lib.N25_6FiberEquiv
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N25_2

/-- The exact equivalent retained joint is weighted by a positive finite retained-field density. -/
theorem proper_retained_weight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S ∧
      S.map Prod.snd=(P.prod volume).map (N25_2.model 1 h) ∧
      Equivalent (S.map (fun z=>(z.1,restrictDist G.A z.2)))
        (J.map (fun z=>(z.1,restrictDist G.A z.2))) ∧
      ∃ d : Fld G.A→ℝ≥0∞,Measurable d ∧
        (∀ᵐ y∂(S.map Prod.snd).map (restrictDist G.A),0<d y ∧ d y<∞) ∧
        (S.map (fun z=>(z.1,restrictDist G.A z.2))).withDensity (d∘Prod.snd)=
          J.map (fun z=>(z.1,restrictDist G.A z.2)) := by
  obtain ⟨S,hS,hMarg,hRay,hRet⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  let W₀ := (P.prod volume).map (N25_2.model 1 h)
  let W := W₀.map (restrictDist G.A)
  let Q := (gffLaw U m).map (restrictDist G.A)
  let f : Fld G.A→Fld G.Y := restrictDist G.Y
  let μ := S.map (fun z=>(z.1,restrictDist G.A z.2))
  let ν := J.map (fun z=>(z.1,restrictDist G.A z.2))
  have hKne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz=>G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A)) ((gffLaw G.W (fun _=>0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U:=U) G.A)=restrictDist G.A from funext (restrictField_eq G.A_U),
    show (restrictField (U:=G.W) G.A)=restrictDist G.A from funext (restrictField_eq G.A_W)] at hEq₁
  have hEq : Equivalent Q W := ⟨hEq₁.1.trans hEq₂.2,hEq₂.1.trans hEq₁.2⟩
  have hm : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  letI := isProbabilityMeasure_gffLaw hU.1.2 hm
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist G.A).aemeasurable).2 inferInstance
  have hf : Measurable f := measurable_restrictDist G.Y
  haveI : IsProbabilityMeasure (Q.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hWY : W.map f=W₀.map (restrictDist G.Y) := by
    rw [Measure.map_map hf (measurable_restrictDist G.A)]
    congr 1
    funext g
    exact N25_2.restrictDist_restrictDist G.Y_A le_top g
  haveI : SigmaFinite (W.map f) := hWY.symm ▸ sigmaFinite_local_unpinned hh.1.measurable G.Yne
  have hμ : μ.map Prod.snd=W := by
    have hres : Measurable (fun z : PlaneRay×PlaneField=>(z.1,restrictDist G.A z.2)) :=
      measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
    change (S.map (fun z=>(z.1,restrictDist G.A z.2))).map Prod.snd=W
    rw [Measure.map_map measurable_snd hres]
    change S.map (restrictDist G.A∘Prod.snd)=W
    rw [←Measure.map_map (measurable_restrictDist G.A) measurable_snd,hMarg]
  let d : Fld G.A→ℝ≥0∞ := ((Q.map f).rnDeriv (W.map f))∘f
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp hf
  have hdp : ∀ᵐ y∂W,0<d y ∧ d y<∞ := ae_of_ae_map hf.aemeasurable
    ((Measure.rnDeriv_pos' (hEq.2.map hf)).and (Measure.rnDeriv_lt_top (Q.map f) (W.map f)))
  refine ⟨S,hS,hMarg,joint_equiv_of_positive_observation_tilt hf hμ hEq hRet.symm,d,hd,?_,hRet⟩
  rw [hMarg]
  exact hdp


/-- On every seam surrounding the compact exit, the actual proper ray
and retained field law are equivalent to the full unpinned absolute
exit intensity's retained observation. This uses the precise already
proved reverse seam density and its positive observation law. -/
theorem proper_retained_equiv {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S ∧
      S.map Prod.snd=(P.prod volume).map (N25_2.model 1 h) ∧
      Equivalent (S.map (fun z=>(z.1,restrictDist G.A z.2)))
        (J.map (fun z=>(z.1,restrictDist G.A z.2))) := by
  obtain ⟨S,hS,hMarg,hEq,_⟩ := proper_retained_weight hh hU hV G hJ
  exact ⟨S,hS,hMarg,hEq⟩

end IGBlueprint.Lib.N25_6
