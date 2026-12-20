import IGBlueprint.Lib.N22_1FixedSeamTransport
import IGBlueprint.Lib.N22_1ProperKilledModel
import IGBlueprint.Lib.N22_1GroundedMean
import IGBlueprint.Lib.N22_1PlaneAmbientLawCountable
import IGBlueprint.Lib.N22_1FieldChar

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N25_2 N21_2 N21_3

/-- Ground the actual full-plane conditional mean and transfer its
entire Gaussian law to the prescribed proper killed law. -/
theorem forward_seam_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K) (hK : IsCompact K) (hKne : K.Nonempty)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {e : PlaneRay} (p : Seed) (s : ℝ) (he : e.admissibleTo s)
    (hTK : e.trace s⊆K) (hb : e.hasBanks p s)
    {W : Measure PlaneField} [IsProbabilityMeasure W] {MW : PlaneField}
    (hMW : Represents MW (e.outside s) (e.mean p s))
    (hChar : ∀ c : CoordJ,W.map (fun g=>g (comb ⊤ c))=gaussianReal (MW (comb ⊤ c)) (greenCov (e.outside s) (comb ⊤ c) (comb ⊤ c)).toNNReal) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
    Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
    Given W (restrictDist G.A) (restrictDist G.E) (Lw.comap (restrictDist G.Y) (measurable_restrictDist _)) ∧
    (P'.rnDeriv W'=ᵐ[W'] d) ∧
    ∃ Q : Measure (Fld U),IsProbabilityMeasure Q ∧ Given Q (restrictDist G.A) id (G.properGlue Lp) ∧
      (∃ MP : Fld U,e.grounded p m s MP ∧ ∀ φ : Test U,
        (Q.map (fun g=>g φ))=gaussianReal (MP φ) (greenCov (points U\e.trace s) φ φ).toNNReal) ∧
      ∃ c : ℝ,0<c ∧ (W.map (restrictDist G.A)).withDensity d=ENNReal.ofReal c • Q.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d
  have hClosed := isClosed_trace e s he.1.1 he.1.2.2.1
  let V : Window := ⟨e.outside s,hClosed.isOpen_compl⟩
  let D : Window := ⟨points U\e.trace s,U.isOpen.sdiff hClosed⟩
  have hDU : D≤U := sdiff_subset
  have hKU : e.trace s⊆points U := hTK.trans (G.KA.trans G.A_U)
  have hV := trace_zbAdmissible_to he.1
  obtain ⟨ν,hν,hνG,hWEq⟩ := plane_gaussian_law_eq_of_comb (V:=V) hV MW hChar
  letI := hν
  obtain ⟨MP,hMP,S,hS,hSsup,hMean⟩ := exists_groundedMean p s hUne hU hm hb hClosed hKU
    (G.ψ_for_trace hTK) hMW
  obtain ⟨Q,hQ,hQChar,⟨ξ,hξ,hξG,hQEq⟩,γ,hγ,hγG,hγEq⟩ :=
    exists_proper_killed_model hU hDU MP
  letI := hQ
  letI := hξ
  letI := hγ
  have hTransport := fixed_seam_transport hh G hK hKne hU hUne hm Lw hLw Lp hLp p s he hTK hb
    (V:=V) (D:=D) rfl rfl hMW hMP S hS hDU hMean hνG hξG hγG (hQEq.symm.trans hγEq)
  obtain ⟨hW₀,hP₀,hWK,hPK,hWext,_,hRN,c,hc,hSeam⟩ := hTransport
  have hEval (φ : Test U) : Q.map (fun g=>g φ)=gaussianReal (MP φ) (greenCov (points U\e.trace s) φ φ).toNNReal := by
    -- The actual ambient extension has Gaussian evaluations; translating
    -- them by the entire distributional mean gives the stated law.
    have hfm : Measurable (fun g : Fld U=>g φ) := measurable_distOn_apply _
    rw [hQEq,Measure.map_map hfm (measurable_add_fld MP)]
    have he : (fun g : Fld U=>g φ)∘(fun g=>g+MP)=(fun x : ℝ=>x+MP φ)∘(fun g : Fld U=>g φ) := by
      funext g
      rfl
    have hAdd : Measurable (fun z : ℝ=>z+MP φ) := measurable_id.add_const _
    rw [he,←Measure.map_map hAdd hfm]
    have hG := hξG.gaussian.hasGaussianLaw_eval φ
    have hLaw := hG.map_eq_gaussianReal
    have hm0 := hξG.centered φ
    have hCov := hξG.covariance_eq' φ φ
    have hvar := covariance_self hG.aemeasurable
    simp only [id_eq] at hLaw hm0 hCov hvar
    rw [hLaw,hm0,←hvar,hCov,gaussianReal_map_add_const,zero_add]
    rfl
  refine ⟨hW₀,hP₀,hWEq.symm ▸ hWext,hRN,Q,hQ,hQEq.symm ▸ hPK,⟨MP,hMP,hEval⟩,c,hc,?_⟩
  simpa only [hWEq,hQEq] using hSeam

end IGBlueprint.Lib.N22_1
