import IGBlueprint.Lib.N22_1ExitSeamSetup
import IGBlueprint.Lib.N22_1DeterministicSeam
import IGBlueprint.Lib.N22_1ProperExteriorGlue
import IGBlueprint.Lib.N22_1PlaneExteriorGlue
import IGBlueprint.Lib.N22_1CollarMarginalAC
import IGBlueprint.Lib.N22_1TraceAdmissible
import IGBlueprint.Lib.N22_1ExteriorMeanCut

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2 N21_3 N30_2EnergyDistribution

/-- The fixed exterior kernels used by a compact exit. These depend
only on the baseline plane and proper field laws. -/
def ExitSeamSetup.planeGlue {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)
    (L : Kernel (Fld G.Y) (Fld G.E)) : Kernel (Fld G.A) PlaneField :=
  (Kernel.id ×ₖ L.comap (restrictDist G.Y) (measurable_restrictDist G.Y)).map
    (glue_field G.J.ψsmooth (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
      (inter_subset_right.trans G.J.ψcomplement))

def ExitSeamSetup.properGlue {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)
    (L : Kernel (Fld G.Y) (Fld G.EU)) : Kernel (Fld G.A) (Fld U) :=
  (Kernel.id ×ₖ L.comap (restrictDist G.Y) (measurable_restrictDist G.Y)).map
    (glue_field G.J.ψsmooth (inter_subset_right.trans (G.J.ψside.trans G.J.Binner))
      (fun z hz=>⟨hz.1,G.J.ψcomplement hz.2⟩))

instance {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)
    (L : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel L] : IsMarkovKernel (G.planeGlue L) :=
  Kernel.IsMarkovKernel.map _ (measurable_glue_field _ _ _)

instance {U O : Window} {K : Set ℂ} (G : ExitSeamSetup U O K)
    (L : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel L] : IsMarkovKernel (G.properGlue L) :=
  Kernel.IsMarkovKernel.map _ (measurable_glue_field _ _ _)

/-- Apply the deterministic seam to the actual fixed exit buffers,
obtaining the normalized forward and reverse resampling laws with
the fixed exterior kernels. -/
theorem fixed_seam_transport {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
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
    {V D : Window} (hV' : points V=(e.trace s)ᶜ) (hD : points D=points U\e.trace s)
    {MW : PlaneField} (hMW : Represents MW (e.outside s) (e.mean p s))
    {MP : Fld U} (hMP : e.grounded p m s MP)
    (S : Test U) (hS : (S:ℂ→ℝ)=e.sourceTerm p s m G.ψ)
    (hDU : D≤U)
    (hMean : MP=restrictField U MW+regular U (fun z=>(1-G.ψ z)*(m z-e.mean p s z))+
        ambientCovDist hUne hU hDU S)
    {ν : Measure PlaneField} [IsProbabilityMeasure ν] (hν : IsZBGFFExtOn V ⊤ id ν)
    {ξ : Measure (Fld U)} [IsProbabilityMeasure ξ] (hξ : IsZBGFFExtOn D U id ξ)
    {γ : Measure PlaneField} [IsProbabilityMeasure γ] (hγ : IsZBGFFExtOn D ⊤ id γ)
    (hγEq : ξ.map (fun T=>T+MP)=γ.map (fun T=>restrictDist U T+MP)) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let WK₀ := ν.map (fun T=>T+MW)
    let PK₀ := ξ.map (fun T=>T+MP)
    let W := W₀.map (restrictDist G.A)
    let Q := P₀.map (restrictDist G.A)
    let WK := WK₀.map (restrictDist G.A)
    let PK := PK₀.map (restrictDist G.A)
    let d := ((Q.map (restrictDist G.Y)).rnDeriv (W.map (restrictDist G.Y)))∘restrictDist G.Y
    Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
    Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
    Given WK₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
    Given PK₀ (restrictDist G.A) id (G.properGlue Lp) ∧
    Given WK₀ (restrictDist G.A) (restrictDist G.E) (Lw.comap (restrictDist G.Y) (measurable_restrictDist _)) ∧
    (∀ᵐ x∂WK,d x≠0 ∧ d x≠∞) ∧
    (Q.rnDeriv W=ᵐ[W] d) ∧ ∃ c : ℝ,0<c ∧ WK.withDensity d=ENNReal.ofReal c • PK := by
  intro W₀ P₀ WK₀ PK₀ W Q WK PK d
  have hTrace : IsCompact (e.trace s) :=
    hK.of_isClosed_subset (isClosed_trace e s he.1.1 he.1.2.2.1) hTK
  have hKU : e.trace s⊆points U := hTK.trans (G.KA.trans G.A_U)
  have hV : ZBAdmissible V := by
    have heq : V=⟨e.outside s,(isClosed_trace e s he.1.1 he.1.2.2.1).isOpen_compl⟩ :=
      Opens.ext (by exact hV')
    rw [heq]
    exact trace_zbAdmissible_to he.1
  have hDV : D≤V := by change points D⊆points V;rw [hD,hV'];exact sdiff_subset_compl _ _
  have hBD : G.B≤D := by
    change points G.B⊆points D
    rw [hD]
    exact fun z hz=>⟨G.B_U hz,fun h=>Set.disjoint_left.1 G.KB (hTK h) hz⟩
  have hCD : G.C≤D := by
    change points G.C⊆points D
    rw [hD]
    exact fun z hz=>⟨G.C_U hz,fun h=>Set.disjoint_left.1 G.KC (hTK h) hz⟩
  have hDne := G.B_nonempty.mono hBD
  have hVne := hDne.mono hDV
  have hYD := (show G.Y≤G.C from fun _ hz=>G.YC.2 (subset_closure hz)).trans hCD
  let E₀ : Window := ⟨thickening (G.r/2) K,isOpen_thickening⟩
  have hE₀b : Bornology.IsBounded (points E₀) :=
    (hK.cthickening (r:=G.r/2)).isBounded.subset (thickening_subset_cthickening _ _)
  have hTE₀ : e.trace s⊆points E₀ := hTK.trans (self_subset_thickening (by linarith [G.pos]) K)
  have hf := (he.1.2.2.2 s le_rfl).2.1.1
  obtain ⟨f,hfs,hfV,hfEq,⟨C,hC,hfb⟩,hfEnergy⟩ := exists_exterior_mean_energy p hTrace hf hb hE₀b hTE₀
  have hfV' : tsupport f⊆points V := by rw [hV'];exact hfV
  have hfEq' : EqOn f (e.mean p s) (cthickening G.r K)ᶜ := by
    apply hfEq.mono
    exact compl_subset_compl.2 (thickening_subset_cthickening_of_le (by linarith [G.pos]) K)
  have hMW' : Represents MW (points V) (e.mean p s) := by rw [hV'];exact hMW
  have hψ := G.ψ_for_trace hTK
  have hθ := G.θ_for_trace hTK
  have hSeam := deterministic_retained_seam hh hK hKne G.pos G.I G.J p s hU hUne hV hVne hDV hDU hDne hD hV'
    G.WU G.Wbounded hTrace hTK G.AW G.XB G.YC G.B_nonempty G.BCne G.B_bounded G.C_bounded G.BC hBD hCD
    G.Xne G.Yne hm hb hψ G.ψone hθ G.θsupport hMW' hMP S hS hMean hfs hfV' hfEq' hfEnergy hC hfb hν hξ hγ hγEq
  have hmV : Harmonic (points V) (e.mean p s) := by rw [hV'];exact hb.1
  obtain ⟨mP,hmP,hRepP⟩ := grounded_represents_harmonic p s hU hDU hD hm hTrace hKU hMP
  have hRefs := seam_law_references hh.1 hU hV (zbAdmissible_mono hDU hU) hDU hm (G.A_nonempty hKne)
    G.AW (fun _ hz=>G.WU.2 (subset_closure hz)) G.Wbounded G.X_A G.Y_A G.XB G.YC G.B_nonempty G.BCne
    G.B_bounded G.C_bounded G.BC hBD hCD (hBD.trans hDV) (hCD.trans hDV) hν hmV hMW' hξ hmP hRepP
  have hWAC : WK₀.map (restrictDist G.Y)≪W₀.map (restrictDist G.Y) :=
    collar_marginal_ac_of_pair le_top G.Y_A (hRefs.2.2.2.1.1.trans hRefs.2.1.2)
  have hPAC : PK₀.map (restrictDist G.Y)≪P₀.map (restrictDist G.Y) :=
    collar_marginal_ac_of_pair G.A_U G.Y_A (hRefs.2.2.2.2.1.trans hRefs.2.2.1.2)
  obtain ⟨T,hT,hTs⟩ := sourceTerm_test p s hm hb hTrace.isClosed hKU hθ
  have hθsup : tsupport G.θ⊆cthickening (5*G.r) K :=
    G.θsupport.trans (cthickening_mono (by linarith [G.pos]) K)
  haveI : IsProbabilityMeasure PK₀ := (Measure.isProbabilityMeasure_map_iff (measurable_add_fld MP).aemeasurable).2 inferInstance
  let Lp' : Kernel (Fld (collarWindow K (5*G.r) (7*G.r)))
      (Fld (U⊓⟨(cthickening (5*G.r) K)ᶜ,isClosed_cthickening.isOpen_compl⟩)) := Lp
  haveI : IsMarkovKernel Lp' := inferInstanceAs (IsMarkovKernel Lp)
  obtain ⟨_,hPG,hPKG⟩ := proper_exterior_glue G.J p s hU hUne hDU hDne hD hTK
    (by linarith [G.pos]) G.A_U hYD hTrace.isClosed hKU hm hb hθ hθsup T hT hMP hγ hγEq hPAC Lp' hLp
  have hOuterC : points G.J.C⊆(cthickening (5*G.r) K)ᶜ :=
    fun z hz hzK=>Set.disjoint_left.1 G.J.Cclosed hzK (subset_closure hz)
  have hCV : G.J.C≤V := by change points G.J.C⊆points V;rw [hV'];exact fun z hz hk=>hOuterC hz (self_subset_cthickening K (hTK hk))
  have hfEqOuter : EqOn f (e.mean p s) (cthickening (5*G.r) K)ᶜ :=
    hfEq'.mono (compl_subset_compl.2 (cthickening_mono (by linarith [G.pos]) K))
  have hfHO : Harmonic (points G.J.C) f := by
    intro z hz
    have heq : f=ᶠ[𝓝 z] e.mean p s := by
      filter_upwards [G.J.C.isOpen.mem_nhds hz] with w hw
      exact hfEqOuter (hOuterC hw)
    exact (InnerProductSpace.harmonicAt_congr_nhds heq).2 (hmV z (hCV hz))
  have hMfo : Represents MW (cthickening (5*G.r) K)ᶜ f := by
    intro φ hφ
    rw [hMW φ (hφ.trans (fun z hz hk=>hz (self_subset_cthickening K (hTK hk))))]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change e.mean p s z*φ z=f z*φ z
      by_cases hz : z∈tsupport φ
      · rw [hfEqOuter (hφ hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  let Lw' : Kernel (Fld (collarWindow K (5*G.r) (7*G.r)))
      (Fld ⟨(cthickening (5*G.r) K)ᶜ,isClosed_cthickening.isOpen_compl⟩) := Lw
  haveI : IsMarkovKernel Lw' := inferInstanceAs (IsMarkovKernel Lw)
  obtain ⟨_,hWG,hWKG,hWKext⟩ := plane_exterior_glue hh hK hKne (by linarith [G.pos] : 0<5*G.r)
    (by linarith [G.pos] : 5*G.r<7*G.r) G.J hV hVne hCV (hYD.trans hDV) hMfo hfs hfV' hfEnergy hC hfb hfHO
    hν hWAC Lw' hLw
  have hWmap (M : Measure PlaneField) :
      (M.map (restrictDist G.A)).map (restrictDist G.Y)=M.map (restrictDist G.Y) := by
    rw [Measure.map_map (measurable_restrictDist G.Y) (measurable_restrictDist G.A),
      show (restrictDist G.Y : Fld G.A→Fld G.Y)∘(restrictDist G.A : PlaneField→Fld G.A)=restrictDist G.Y from
        funext (InteractingSLE.GFF.restrictDist_restrictDist G.Y_A le_top)]
  have hWAC' : WK.map (restrictDist G.Y)≪W.map (restrictDist G.Y) := by
    change (WK₀.map (restrictDist G.A)).map (restrictDist G.Y)≪(W₀.map (restrictDist G.A)).map (restrictDist G.Y)
    rwa [hWmap,hWmap]
  haveI : SigmaFinite (W.map (restrictDist G.Y)) := by
    change (SigmaFinite ((W₀.map (restrictDist G.A)).map (restrictDist G.Y)))
    rw [hWmap]
    exact sigmaFinite_local_unpinned hh.1.measurable G.Yne
  haveI : IsProbabilityMeasure (gffLaw U m) := isProbabilityMeasure_gffLaw hU
    ((continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
  have hQR : W.map (restrictDist G.Y)≪Q.map (restrictDist G.Y) :=
    hRefs.1.2.map (measurable_restrictDist G.Y)
  have hd0 := (Measure.rnDeriv_pos' hQR).mono fun _ hx=>hx.ne'
  have hdt := (Measure.rnDeriv_lt_top (Q.map (restrictDist G.Y)) (W.map (restrictDist G.Y))).mono fun _ hx=>hx.ne
  have hd := ae_of_ae_map (measurable_restrictDist G.Y).aemeasurable (hWAC'.ae_le (hd0.and hdt))
  exact ⟨hWG,hPG,hWKG,hPKG,hWKext,hd,hSeam.1,hSeam.2⟩

end IGBlueprint.Lib.N22_1
