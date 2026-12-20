import IGBlueprint.Lib.N22_1SeamProperOutside
import IGBlueprint.Lib.N22_1ExteriorGlueScalar
import IGBlueprint.Lib.N22_1ProperBaselineModel

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2

/-- For a fixed outer collar, the proper exterior disintegration
chosen from the baseline law also resamples each killed field,
with its full trace distribution already carried in the retained field. -/
theorem proper_exterior_glue {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D : Window} {e : PlaneRay} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hDU : D≤U) (hDne : (points D).Nonempty) (hD : points D=points U\e.trace s)
    (hTK : e.trace s⊆K) (ha : 0<a)
    (hAU : thickening d K⊆points U)
    (hYD : collarWindow K a d≤D)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    {m θ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hθ : plateau (e.trace s) U θ 1) (hθK : tsupport θ⊆cthickening a K)
    (S : Test U) (hSource : (S:ℂ→ℝ)=e.sourceTerm p s m θ)
    {MP : Fld U} (hMP : e.grounded p m s MP)
    {γ : Measure PlaneField} [IsProbabilityMeasure γ] (hγ : IsZBGFFExtOn D ⊤ id γ)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q] (hQ : Q=γ.map (fun T=>restrictDist U T+MP))
    (hAC : Q.map (restrictDist (collarWindow K a d))≪(gffLaw U m).map (restrictDist (collarWindow K a d)))
    (L : Kernel (Fld (collarWindow K a d)) (Fld (U⊓⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩)))
    [IsMarkovKernel L]
    (hL : Given (gffLaw U m) (restrictDist (collarWindow K a d))
      (restrictDist (U⊓⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩)) L) :
    let A : Window := ⟨thickening d K,isOpen_thickening⟩
    let E : Window := U⊓⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩
    let H : points U∩tsupport J.ψ⊆points A := inter_subset_right.trans (J.ψside.trans J.Binner)
    let H' : points U∩tsupport (fun z=>1-J.ψ z)⊆points E :=
      fun z hz=>⟨hz.1,J.ψcomplement hz.2⟩
    let L' := (Kernel.id ×ₖ L.comap (restrictDist (collarWindow K a d) : Fld A→Fld (collarWindow K a d))
      (measurable_restrictDist _)).map (glue_field J.ψsmooth H H')
    IsMarkovKernel L' ∧ Given (gffLaw U m) (restrictDist A) id L' ∧ Given Q (restrictDist A) id L' := by
  intro A E H H' L'
  have hYA : collarWindow K a d≤A := fun _ hz=>hz.1
  have hEU : E≤U := inf_le_left
  have hED : E≤D := by
    change points E⊆points D
    rw [hD]
    exact fun z hz=>⟨hz.1,fun h=>hz.2 (self_subset_cthickening K (hTK h))⟩
  have hYE : collarWindow K a d≤E := le_inf (hYD.trans hDU) (fun _ hz=>hz.2)
  obtain ⟨ν,hν,hνG,hνEq⟩ := exists_proper_baseline_plane_model hU hm
  letI := hν
  letI : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hU
    ((continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
  let F := fun T : PlaneField=>restrictDist U T+regular U m
  let G := fun T : PlaneField=>restrictDist U T+MP
  have hFm : Measurable F := (measurable_add_fld _).comp (measurable_restrictDist U)
  have hGm : Measurable G := (measurable_add_fld _).comp (measurable_restrictDist U)
  have hRead := seam_proper_outside J p s hU hUne hDU hDne hD hTK ha hAU hED hYA hYE
    J.retained_exterior_orth inf_le_right hK hKU hνG hγ hm hb hθ hθK S hSource hMP
  have hShared (φ : Test E) : ∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (gffLaw U m) (restrictDist A) (fun x=>restrictDist E x φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given Q (restrictDist A) (fun x=>restrictDist E x φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
    obtain ⟨r,v,hr,h₁,h₂⟩ := hRead φ
    have hRm := hr.comp (measurable_restrictDist (D:=A) (collarWindow K a d))
    have hKm : Measurable (fun y : Fld A=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) :=
      measurable_gaussianReal.comp (hRm.prodMk measurable_const)
    have h₁' := N20_0.given_map_of_comp hFm (measurable_restrictDist A).aemeasurable
      ((measurable_distOn_apply φ).comp (measurable_restrictDist E)).aemeasurable hKm h₁
    have h₂' := N20_0.given_map_of_comp hGm (measurable_restrictDist A).aemeasurable
      ((measurable_distOn_apply φ).comp (measurable_restrictDist E)).aemeasurable hKm h₂
    exact ⟨r,v,hr,hνEq.symm ▸ h₁',hQ.symm ▸ h₂'⟩
  obtain ⟨hM,hP,hQ',_⟩ := exterior_glue_of_scalar hAU hYA hEU J.ψsmooth H H' hAC L hL hShared
  exact ⟨hM,hP,hQ'⟩

end IGBlueprint.Lib.N22_1
