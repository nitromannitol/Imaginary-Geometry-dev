import IGBlueprint.Lib.N22_1SeamPlaneOutside
import IGBlueprint.Lib.N22_1ExteriorGlueScalar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2

/-- The fixed outer collar supplies the whole-plane resampling kernel
and the exterior disintegration of each conditioned killed field. -/
theorem plane_exterior_glue {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {a d : ℝ} (ha : 0<a) (had : a<d)
    (J : SeamCollarData K a d)
    {D : Window} (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    (hCD : J.C≤D) (hYD : collarWindow K a d≤D)
    {M : PlaneField} {f : ℂ→ℝ} (hM : Represents M (cthickening a K)ᶜ f)
    (hf : smooth f) (hfD : tsupport f⊆points D)
    (hEnergy : Integrable (fun z=>‖fderiv ℝ f z‖^2))
    {C : ℝ} (hC : 0≤C) (hBound : ∀ z,|f z|≤C)
    (hH : Harmonic (points J.C) f)
    {ν : Measure PlaneField} [IsProbabilityMeasure ν] (hν : IsZBGFFExtOn D ⊤ id ν)
    (hAC : (ν.map (fun T=>T+M)).map (restrictDist (collarWindow K a d))≪
      ((P.prod volume).map (model 1 h)).map (restrictDist (collarWindow K a d)))
    (L : Kernel (Fld (collarWindow K a d)) (Fld ⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩))
    [IsMarkovKernel L]
    (hL : Given ((P.prod volume).map (model 1 h)) (restrictDist (collarWindow K a d))
      (restrictDist ⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩) L) :
    let A : Window := ⟨thickening d K,isOpen_thickening⟩
    let E : Window := ⟨(cthickening a K)ᶜ,isClosed_cthickening.isOpen_compl⟩
    let H : points (⊤:Window)∩tsupport J.ψ⊆points A := inter_subset_right.trans (J.ψside.trans J.Binner)
    let H' : points (⊤:Window)∩tsupport (fun z=>1-J.ψ z)⊆points E :=
      inter_subset_right.trans J.ψcomplement
    let L' := (Kernel.id ×ₖ L.comap (restrictDist (collarWindow K a d) : Fld A→Fld (collarWindow K a d))
      (measurable_restrictDist _)).map (glue_field J.ψsmooth H H')
    IsMarkovKernel L' ∧ Given ((P.prod volume).map (model 1 h)) (restrictDist A) id L' ∧
      Given (ν.map (fun T=>T+M)) (restrictDist A) id L' ∧
      Given (ν.map (fun T=>T+M)) (restrictDist A) (restrictDist E)
        (L.comap (restrictDist (collarWindow K a d)) (measurable_restrictDist _)) := by
  intro A E H H' L'
  have hYA : collarWindow K a d≤A := fun _ hz=>hz.1
  have hYE : collarWindow K a d≤E := fun _ hz=>hz.2
  have hAne : (points A).Nonempty := hKne.mono (self_subset_thickening (ha.trans had) K)
  have hYne := collarWindow_nonempty hK hKne ha had
  let W := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 J.α)) x.2
  let G := fun x : PlaneField=>x+M
  have hWm : Measurable W := measurable_shift_eval.comp (measurable_snd.prodMk
    ((pinned_intensity_eq hh.1 J.α J.mass).2.1.measurable.comp measurable_fst))
  have hGm : Measurable G := measurable_add_fld _
  have hRead := seam_plane_outside J hD hDne hCD hYA hYD hYE
    J.retained_exterior_orth subset_rfl hAne hh hν hM hf hfD hEnergy hC hBound hH
  have hShared (φ : Test E) : ∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given ((P.prod volume).map (model 1 h)) (restrictDist A) (fun x=>restrictDist E x φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given (ν.map (fun T=>T+M)) (restrictDist A) (fun x=>restrictDist E x φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
    obtain ⟨r,v,hr,h₁,h₂⟩ := hRead φ
    have hRm := hr.comp (measurable_restrictDist (D:=A) (collarWindow K a d))
    have hKm : Measurable (fun y : Fld A=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) :=
      measurable_gaussianReal.comp (hRm.prodMk measurable_const)
    have h₁' := N20_0.given_map_of_comp hWm (measurable_restrictDist A).aemeasurable
      ((measurable_distOn_apply φ).comp (measurable_restrictDist E)).aemeasurable hKm h₁
    have h₂' := N20_0.given_map_of_comp hGm (measurable_restrictDist A).aemeasurable
      ((measurable_distOn_apply φ).comp (measurable_restrictDist E)).aemeasurable hKm h₂
    exact ⟨r,v,hr,(pinned_intensity_eq hh.1 J.α J.mass).2.2 ▸ h₁',h₂'⟩
  haveI : SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist A)) :=
    sigmaFinite_local_unpinned hh.1.measurable hAne
  haveI : SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist (collarWindow K a d))) :=
    sigmaFinite_local_unpinned hh.1.measurable hYne
  exact exterior_glue_of_scalar le_top hYA le_top J.ψsmooth H H' hAC L hL hShared

end IGBlueprint.Lib.N22_1
