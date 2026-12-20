import IGBlueprint.Lib.N22_1FixedSeamTransport
import IGBlueprint.Lib.N22_1ReverseGroundedMean
import IGBlueprint.Lib.N22_1ReverseTilt
import IGBlueprint.Lib.N22_1ProperAmbientPlane

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2 N21_3 N30_2EnergyDistribution

/-- Reverse grounding and resampling the proper conditional law gives
the full-plane Gaussian conditional mean, including any distribution
carried on the stopped trace. -/
theorem reverse_seam_law_with_proper {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K) (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {e : PlaneRay} (p : Seed) (s : ℝ) (he : e.admissibleTo s) (hTK : e.trace s⊆K)
    {MP : Fld U} (hMP : e.grounded p m s MP)
    {D : Window} (hD : points D=points U\e.trace s)
    {ξ : Measure (Fld U)} [IsProbabilityMeasure ξ] (hξ : IsZBGFFExtOn D U id ξ)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q] (hQ : Q=ξ.map (fun T=>T+MP))
    (hQChar : ∀ φ : Test U,(∫ T,cis (T φ)∂Q)=charGaussian (MP φ) (greenCov (points D) φ φ)) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
    Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
    (P'.rnDeriv W'=ᵐ[W'] d) ∧
    Given Q (restrictDist G.A) id (G.properGlue Lp) ∧
    ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ MW : PlaneField,Represents MW (e.outside s) (e.mean p s) ∧ ∀ φ : PlaneTest,
        W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (e.outside s) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (Q.map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d
  have hClosed := isClosed_trace e s he.1.1 he.1.2.2.1
  let V : Window := ⟨e.outside s,hClosed.isOpen_compl⟩
  have hDU : D≤U := by change points D⊆points U;rw [hD];exact sdiff_subset
  have hKU : e.trace s⊆points U := hTK.trans (G.KA.trans G.A_U)
  have hV := trace_zbAdmissible_to he.1
  obtain ⟨MW,hMW,S,hS,hSsup,hMean⟩ := exists_reverse_groundedMean p s hUne hU hm hClosed hKU
    (G.ψ_for_trace hTK) hMP
  have hDwin : D=⟨points U\e.trace s,U.isOpen.sdiff hClosed⟩ := Opens.ext hD
  subst D
  have hMean' : MP=restrictField U MW+regular U (fun z=>(1-G.ψ z)*(m z-e.mean p s z))+
    ambientCovDist hUne hU hDU S := hMean
  obtain ⟨γ,hγ,hγG,hγEq⟩ := proper_ambient_law_as_plane (zbAdmissible_mono hDU hU) MP (fun c=>hQChar _)
  letI := hγ
  obtain ⟨ν,hν,hνG,hνChar⟩ := exists_plane_ambient_zb_law hV
  letI := hν
  let W := ν.map (fun T=>T+MW)
  haveI : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff (measurable_add_fld MW).aemeasurable).2 inferInstance
  have hTransport := fixed_seam_transport hh G hK hKne hU hUne hm Lw hLw Lp hLp p s he hTK hMP.1
    (V:=V) rfl rfl hMW hMP S hS hDU hMean' hνG hξ hγG (hQ.symm.trans hγEq)
  obtain ⟨hW₀,hP₀,hWK,hPK,hWext,hd,hRN,c,hc,hSeam⟩ := hTransport
  have hEval (φ : PlaneTest) : W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (e.outside s) φ φ).toNNReal := by
    have hfm : Measurable (fun g : PlaneField=>g φ) := measurable_distOn_apply _
    rw [show W=ν.map (fun T=>T+MW) from rfl,Measure.map_map hfm (measurable_add_fld MW)]
    have he : (fun g : PlaneField=>g φ)∘(fun g=>g+MW)=(fun x : ℝ=>x+MW φ)∘(fun g : PlaneField=>g φ) := by
      funext g
      rfl
    have hAdd : Measurable (fun z : ℝ=>z+MW φ) := measurable_id.add_const _
    rw [he,←Measure.map_map hAdd hfm]
    have hG := hνG.gaussian.hasGaussianLaw_eval φ
    have hLaw := hG.map_eq_gaussianReal
    have hm0 := hνG.centered φ
    have hCov := hνG.covariance_eq' φ φ
    have hvar := covariance_self hG.aemeasurable
    simp only [id_eq] at hLaw hm0 hCov hvar
    rw [hLaw,hm0,←hvar,hCov,gaussianReal_map_add_const,zero_add]
    rfl
  have hdm : Measurable d := (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist G.Y)
  have hc0 : ENNReal.ofReal c≠0 := ENNReal.ofReal_ne_zero_iff.2 hc
  have hct : ENNReal.ofReal c≠∞ := ENNReal.ofReal_ne_top
  have hReverse := reverse_seam_tilt hdm hc0 hct (hd.mono fun _ h=>h.1) (hd.mono fun _ h=>h.2) hSeam
  refine ⟨hW₀,hP₀,hRN,hQ.symm ▸ hPK,W,inferInstance,hWK,⟨MW,hMW,hEval⟩,_,ENNReal.inv_ne_zero.2 hct,ENNReal.inv_ne_top.2 hc0,?_⟩
  simpa only [hQ] using hReverse

/-- Reverse grounding and resampling the proper conditional law gives
the full-plane Gaussian conditional mean, including any distribution
carried on the stopped trace. -/
theorem reverse_seam_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K) (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {e : PlaneRay} (p : Seed) (s : ℝ) (he : e.admissibleTo s) (hTK : e.trace s⊆K)
    {MP : Fld U} (hMP : e.grounded p m s MP)
    {D : Window} (hD : points D=points U\e.trace s)
    {ξ : Measure (Fld U)} [IsProbabilityMeasure ξ] (hξ : IsZBGFFExtOn D U id ξ)
    {Q : Measure (Fld U)} [IsProbabilityMeasure Q] (hQ : Q=ξ.map (fun T=>T+MP))
    (hQChar : ∀ φ : Test U,(∫ T,cis (T φ)∂Q)=charGaussian (MP φ) (greenCov (points D) φ φ)) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
    Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
    (P'.rnDeriv W'=ᵐ[W'] d) ∧
    ∃ W : Measure PlaneField,IsProbabilityMeasure W ∧ Given W (restrictDist G.A) id (G.planeGlue Lw) ∧
      (∃ MW : PlaneField,Represents MW (e.outside s) (e.mean p s) ∧ ∀ φ : PlaneTest,
        W.map (fun g=>g φ)=gaussianReal (MW φ) (greenCov (e.outside s) φ φ).toNNReal) ∧
      ∃ c : ℝ≥0∞,c≠0 ∧ c≠∞ ∧ (Q.map (restrictDist G.A)).withDensity (fun x=>(d x)⁻¹)=c • W.map (restrictDist G.A) := by
  obtain ⟨hW₀,hP₀,hRN,_,hRest⟩ := reverse_seam_law_with_proper hh G hK hKne hU hUne hm
    Lw hLw Lp hLp p s he hTK hMP hD hξ hQ hQChar
  exact ⟨hW₀,hP₀,hRN,hRest⟩

end IGBlueprint.Lib.N22_1
