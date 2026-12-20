import IGBlueprint.Lib.N22_1CollarPairEquiv
import IGBlueprint.Lib.N22_1AmbientCollarEquiv
import IGBlueprint.Lib.N22_1CandidateLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2

/-- All four actual retained Gaussian laws share the same independent
collar reference product. The baseline retained laws have the same
null sets as one another. -/
theorem seam_law_references {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {U V D A W X Y B C : Window}
    (hU : ZBAdmissible U) (hV : ZBAdmissible V) (hD : ZBAdmissible D) (hDU : D≤U)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (hAne : (points A).Nonempty) (hAW : insideCompactly A W) (hWU : W≤U)
    (hWb : Bornology.IsBounded (points W))
    (hXA : X≤A) (hYA : Y≤A) (hXB : insideCompactly X B) (hYC : insideCompactly Y C)
    (hBne : (points B).Nonempty) (hBCne : (points (B⊔C)).Nonempty)
    (hBb : Bornology.IsBounded (points B)) (hCb : Bornology.IsBounded (points C))
    (hBC : Disjoint (points B) (points C))
    (hBD : B≤D) (hCD : C≤D) (hBV : B≤V) (hCV : C≤V)
    {ν : Measure PlaneField} [IsProbabilityMeasure ν] (hν : IsZBGFFExtOn V ⊤ id ν)
    {MW : PlaneField} {mW : ℂ→ℝ} (hmW : Harmonic (points V) mW) (hMW : Represents MW (points V) mW)
    {ξ : Measure (Fld U)} [IsProbabilityMeasure ξ] (hξ : IsZBGFFExtOn D U id ξ)
    {MP : Fld U} {mP : ℂ→ℝ} (hmP : Harmonic (points D) mP) (hMP : Represents MP (points D) mP) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let WK₀ := ν.map (fun T=>T+MW)
    let PK₀ := ξ.map (fun T=>T+MP)
    let W' := W₀.map (restrictDist A)
    let P' := P₀.map (restrictDist A)
    let WK' := WK₀.map (restrictDist A)
    let PK' := PK₀.map (restrictDist A)
    let H := fun T : Fld A=>(restrictDist X T,restrictDist Y T)
    let ref := ((gffLaw B (fun _=>0)).map (restrictDist X)).prod ((gffLaw C (fun _=>0)).map (restrictDist Y))
    Equivalent P' W' ∧ Equivalent (W'.map H) ref ∧ Equivalent (P'.map H) ref ∧
    Equivalent (WK'.map H) ref ∧ Equivalent (PK'.map H) ref := by
  intro W₀ P₀ WK₀ PK₀ W' P' WK' PK' H ref
  have hAW' : A≤W := fun _ hz=>hAW.2 (subset_closure hz)
  have hAU := hAW'.trans hWU
  have hWne : (points W).Nonempty := hAne.mono hAW'
  have h₁ := proper_equiv_ref hU hm hWU hAW.1 hAW.2 hWne
  have h₂ := unpinned_local_equiv hWb hWne hAW hh
  rw [show (restrictField (U:=U) A)=restrictDist A from funext (restrictField_eq hAU),
    show (restrictField (U:=W) A)=restrictDist A from funext (restrictField_eq hAW')] at h₁
  have hWP : Equivalent P' W' := ⟨h₁.1.trans h₂.2,h₂.1.trans h₁.2⟩
  have hWPair := plane_joint_collars_equiv hh hXB hYC hBb hCb hBne hBC
  have hPPair := proper_joint_collars_equiv hU hm hXB hYC hBb hCb hBne hBC (hBD.trans hDU) (hCD.trans hDU)
  have hWKPair := ambient_collar_equiv_product le_top hV hν hmW hMW hBV hCV hBCne (hBb.union hCb) hBC hXB hYC
  have hPKPair := ambient_collar_equiv_product hDU hD hξ hmP hMP hBD hCD hBCne (hBb.union hCb) hBC hXB hYC
  have hHm : Measurable H := (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  have he {L : Window} (hAL : A≤L) (M : Measure (Fld L)) :
      (M.map (restrictDist A)).map H=M.map (fun T=>(restrictDist X T,restrictDist Y T)) := by
    rw [Measure.map_map hHm (measurable_restrictDist A)]
    congr 1
    funext T
    exact Prod.ext (N25_2.restrictDist_restrictDist hXA hAL _) (N25_2.restrictDist_restrictDist hYA hAL _)
  have hWK' : Equivalent (WK₀.map (fun T=>(restrictDist X T,restrictDist Y T))) ref := by
    rw [show WK₀=ν.map (fun T=>T+MW) from rfl,
      Measure.map_map ((measurable_restrictDist X).prodMk (measurable_restrictDist Y)) (measurable_add_fld MW)]
    exact hWKPair
  have hPK' : Equivalent (PK₀.map (fun T=>(restrictDist X T,restrictDist Y T))) ref := by
    rw [show PK₀=ξ.map (fun T=>T+MP) from rfl,
      Measure.map_map ((measurable_restrictDist X).prodMk (measurable_restrictDist Y)) (measurable_add_fld MP)]
    exact hPKPair
  refine ⟨hWP,?_,?_,?_,?_⟩
  · rw [show W'=W₀.map (restrictDist A) from rfl,he le_top];exact hWPair
  · rw [show P'=P₀.map (restrictDist A) from rfl,he hAU];exact hPPair
  · rw [show WK'=WK₀.map (restrictDist A) from rfl,he le_top];exact hWK'
  · rw [show PK'=PK₀.map (restrictDist A) from rfl,he hAU];exact hPK'

end IGBlueprint.Lib.N22_1
