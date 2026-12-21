import IGBlueprint.Lib.N28_2RetainedKernel
import IGBlueprint.Lib.N22_1ReverseAbsoluteExit
import IGBlueprint.Lib.N21_2GoodCode

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 N25_2 LQGMetric InteractingSLE.GFF

/-- The reverse seam identity, read on the genuine continuous ray
code, is exactly a field-observation tilt of the common absolute
plane exit intensity. -/
theorem proper_retained_code_tilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U V O A : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U)
    (G : ExitSeamSetup U O (closure (points V))) (hA : G.A=A)
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S ∧
      S.map Prod.snd=(P.prod volume).map (model 1 h) ∧
      ∃ d : Fld A→ℝ≥0∞,Measurable d ∧
        J.map (fun x=>(restrictDist A x.2,encodePlane x.1))=
          (S.map (fun x=>(restrictDist A x.2,encodePlane x.1))).withDensity (d∘Prod.fst) := by
  subst A
  obtain ⟨S,hS,hField,hRay,hRet⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  let W := ((P.prod volume).map (model 1 h)).map (restrictDist G.A)
  let Q := (gffLaw U m).map (restrictDist G.A)
  let d : Fld G.A→ℝ≥0∞ := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
  have hd : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _)
  let F (x : PlaneRay×Fld G.A) := (x.2,encodePlane x.1)
  have hF : Measurable F := measurable_snd.prodMk (measurable_encodePlane.comp measurable_fst)
  have H := congrArg (Measure.map F) hRet.symm
  change (J.map (fun z=>(z.1,restrictDist G.A z.2))).map F=
    ((S.map (fun z=>(z.1,restrictDist G.A z.2))).withDensity ((d∘Prod.fst)∘F)).map F at H
  rw [map_withDensity_read hF (hd.comp measurable_fst),
    Measure.map_map hF (measurable_fst.prodMk ((measurable_restrictDist _).comp measurable_snd)),
    Measure.map_map hF (measurable_fst.prodMk ((measurable_restrictDist _).comp measurable_snd))] at H
  exact ⟨S,hS,hField,d,hd,H⟩

/-- Any two proper-domain compact exits sharing an interior seam
have the same conditional path code given the field retained there.
The uniqueness premise is the full absolute compact-exit uniqueness
from the proof of the original 22.1 input. -/
theorem common_proper_retained_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {p : Seed} {U U' V O O' A : Window} {m m' : ℂ→ℝ}
    (hU : properData U m) (hU' : properData U' m') (hV : exitWindow V U) (hV' : exitWindow V U')
    (G : ExitSeamSetup U O (closure (points V))) (G' : ExitSeamSetup U' O' (closure (points V)))
    (hA : G.A=A) (hA' : G'.A=A)
    {J : Measure (ExitPair U)} {J' : Measure (ExitPair U')}
    (hJ : ExitPrescription p m V J) (hJ' : ExitPrescription p m' V J')
    (hUnique : ∀ S S' : Measure (PlaneRay×PlaneField),AbsoluteExitLaw p V S → AbsoluteExitLaw p V S' →
      S.map Prod.snd=(P.prod volume).map (model 1 h) → S'.map Prod.snd=(P.prod volume).map (model 1 h) → S=S') :
    ∃ K : Kernel (Fld A) PlaneCode,∃ _ : IsMarkovKernel K,
      Given J (fun x=>restrictDist A x.2) (fun x=>encodePlane x.1) K ∧
      Given J' (fun x=>restrictDist A x.2) (fun x=>encodePlane x.1) K := by
  obtain ⟨S,hS,hSfield,d,hd,hRet⟩ := proper_retained_code_tilt hh hU hV G hA hJ
  obtain ⟨S',hS',hSfield',d',hd',hRet'⟩ := proper_retained_code_tilt hh hU' hV' G' hA' hJ'
  have hEq := hUnique S S' hS hS' hSfield hSfield'
  rw [←hEq] at hRet'
  let μ := S.map (fun x=>(restrictDist A x.2,encodePlane x.1))
  have hAne : (points A).Nonempty := by rw [←hA]; exact G.A_nonempty ⟨0,subset_closure hV.1⟩
  have hμMap : μ.map Prod.fst=((P.prod volume).map (model 1 h)).map (restrictDist A) := by
    rw [Measure.map_map measurable_fst (((measurable_restrictDist A).comp measurable_snd).prodMk
      (measurable_encodePlane.comp measurable_fst))]
    change S.map (restrictDist A∘Prod.snd)=_
    rw [←Measure.map_map (measurable_restrictDist A) measurable_snd,hSfield]
  letI : SigmaFinite (μ.map Prod.fst) := hμMap.symm ▸ sigmaFinite_local_unpinned hh.1.measurable hAne
  obtain ⟨K,hK,hKjoint⟩ := exists_retained_kernel μ
  letI := hK
  letI := hJ.1.1
  letI := hJ'.1.1
  exact ⟨K,hK,given_retained_tilt μ K hKjoint J _ _ ((measurable_restrictDist A).comp measurable_snd)
    (measurable_encodePlane.comp measurable_fst) d hd hRet,
    given_retained_tilt μ K hKjoint J' _ _ ((measurable_restrictDist A).comp measurable_snd)
      (measurable_encodePlane.comp measurable_fst) d' hd' hRet'⟩

end IGBlueprint.Lib.N28_2
