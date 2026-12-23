import IGBlueprint.Lib.N80_5FinGrfSb

/-! # Node 80.5: the seam comparison of node 22.1 for a hull in place of a trace (3 of 4)

See `N80_5FinGrfSa`: the theorems of `N22_1*` with the same names, `Hull` in place of `PlaneRay`. -/

set_option autoImplicit false

noncomputable section

/-! ### From `N22_1SeamProperOutside` -/

section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- Given the retained field, every exterior proper-field scalar
reader depends on the common collar alone and agrees after killing
the actual stopped trace. -/
theorem seam_proper_outside {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D A E : Window} {e : Hull} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hDU : D≤U) (hDne : (points D).Nonempty) (hD : points D=points U\e.trace s)
    (hKA : e.trace s⊆K) (ha : 0<a)
    (hAU : A≤U) (hED : E≤D)
    (hYA : collarWindow K a d≤A) (hYE : collarWindow K a d≤E)
    (hA : points A⊆points (collarWindow K a d)∪(closure (points J.C))ᶜ)
    (hE : points E⊆(cthickening a K)ᶜ)
    (hK : IsClosed (e.trace s)) (hKU : e.trace s⊆points U)
    {h : Ω→PlaneField} (hh : IsZBGFFExtOn U ⊤ h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1) (hψK : tsupport ψ⊆cthickening a K)
    (S : Test U) (hSource : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    {MP : Fld U} (hM : e.grounded p m s MP) :
    let F := fun x : Ω=>restrictDist U (h x)+regular U m
    let G := fun x : Ξ=>restrictDist U (g x)+MP
    ∀ φ : Test E,∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (restrictDist A∘F) (fun x=>restrictDist E (F x) φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given Q (restrictDist A∘G) (fun x=>restrictDist E (G x) φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
  intro F G
  have hEU := hED.trans hDU
  have hYD := hYE.trans hED
  have hYC : points U∩points J.C⊆points D := by
    rw [hD]
    intro z hz
    exact ⟨hz.1,fun hzK=>Set.disjoint_left.1 J.Cclosed (self_subset_cthickening K (hKA hzK)) (subset_closure hz.2)⟩
  have hψB : Disjoint (tsupport ψ) (points J.C) := J.Cclosed.mono hψK subset_closure
  have hψE : Disjoint (tsupport ψ) (points E) := Set.disjoint_left.2 fun z hz hzE=>hE hzE (hψK hz)
  obtain ⟨N,hN,hKN,hOne⟩ := hψ.2.2.2
  have hN' : IsOpen (N∩points U) := hN.inter U.isOpen
  have hSψ := (ground_source_support p s hm hb hN' inter_subset_right (fun z hz=>hOne hz.1)).1
  have hSB : Disjoint (tsupport S) (points J.C) := by rw [hSource];exact hψB.mono_left hSψ
  have hFm : Measurable F := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hh.measurable)
  have hGm : Measurable G := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hg.measurable)
  have hRead : ∀ φ : Test E,Disjoint (tsupport φ) (points J.B)→
      ∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given P (restrictDist A∘F) (fun x=>F x (testIncl E U φ))
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given Q (restrictDist A∘G) (fun x=>G x (testIncl E U φ))
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
    intro φ hφ
    have hφE : tsupport (testIncl E U φ)⊆points E := by rw [coe_testIncl hEU];exact φ.tsupport_subset
    have hφB : Disjoint (tsupport (testIncl E U φ)) (points J.B) := by rw [coe_testIncl hEU];exact hφ
    exact outer_proper_retained_reader p s hU hUne hDU hDne hD hYC hYD hYA hAU hED hYE hA hK hKU
      hh hg hm hb hψ hψ hψE hψB hψB S hSB hSource hM J.disj.symm J.θsmooth J.ψsmooth
      J.θgrad J.ψgrad J.abs_θ J.abs_ψ J.θside J.ψside (J.transition_swap.trans J.Zcollar)
      (testIncl E U φ) hφE hφB
  exact common_retained_scalar_reader_of_split hEU hEU hAU hAU hYA
    ((measurable_restrictDist A).comp hFm) ((measurable_restrictDist A).comp hGm)
    hFm hGm (fun _=>rfl) (fun _=>rfl)
    ((inter_subset_inter_left _ hE).trans J.exterior_retained_split) hRead

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1ProperExteriorGlue` -/

section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2

/-- For a fixed outer collar, the proper exterior disintegration
chosen from the baseline law also resamples each killed field,
with its full trace distribution already carried in the retained field. -/
theorem proper_exterior_glue {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D : Window} {e : Hull} (p : Seed) (s : ℝ)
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

end IGBlueprint.Lib.N22_1.HullForm

end

/-! ### From `N22_1DeterministicSeam` -/

section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1.HullForm
open IGBlueprint N25_2 N21_2 N30_2EnergyDistribution

/-- Deterministic seam comparison for one actual stopped trace.
Both exterior Gaussian laws and the two inner conditional readers
use the same fixed collars, independent of the drawn history. -/
theorem deterministic_retained_seam {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {r : ℝ} (hr : 0<r)
    (I : SeamCollarData K r (3*r)) (J : SeamCollarData K (5*r) (7*r))
    {U V D O B C : Window} {e : Hull} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hDU : D≤U) (hDne : (points D).Nonempty)
    (hD : points D=points U\e.trace s) (hV' : points V=(e.trace s)ᶜ)
    (hOU : insideCompactly O U) (hOb : Bornology.IsBounded (points O))
    (hTrace : IsCompact (e.trace s)) (hTK : e.trace s⊆K)
    (hAO : insideCompactly (⟨thickening (7*r) K,isOpen_thickening⟩ : Window) O)
    (hXB : insideCompactly (collarWindow K r (3*r)) B)
    (hYC : insideCompactly (collarWindow K (5*r) (7*r)) C)
    (hBne : (points B).Nonempty) (hBCne : (points (B⊔C)).Nonempty)
    (hBb : Bornology.IsBounded (points B)) (hCb : Bornology.IsBounded (points C))
    (hBC : Disjoint (points B) (points C))
    (hBD : B≤D) (hCD : C≤D)
    (hXne : (points (collarWindow K r (3*r))).Nonempty)
    (hYne : (points (collarWindow K (5*r) (7*r))).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    {ψ θ : ℂ→ℝ} (hψ : plateau (e.trace s) U ψ 1)
    (hψone : EqOn ψ 1 (thickening (7*r) K))
    (hθ : plateau (e.trace s) U θ 1) (hθsup : tsupport θ⊆cthickening r K)
    {MW : PlaneField} (hMW : Represents MW (points V) (e.mean p s))
    {MP : Fld U} (hMP : e.grounded p m s MP)
    (S : Test U) (hS : (S:ℂ→ℝ)=e.sourceTerm p s m ψ)
    (hMean : MP=restrictField U MW+regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
      ambientCovDist hUne hU hDU S)
    {f : ℂ→ℝ} (hf : smooth f) (hfV : tsupport f⊆points V)
    (hfEq : EqOn f (e.mean p s) (cthickening r K)ᶜ)
    (hfEnergy : Integrable (fun z=>‖fderiv ℝ f z‖^2)) {L : ℝ} (hL : 0≤L) (hfBound : ∀ z,|f z|≤L)
    {ν : Measure PlaneField} [IsProbabilityMeasure ν] (hν : IsZBGFFExtOn V ⊤ id ν)
    {ξ : Measure (Fld U)} [IsProbabilityMeasure ξ] (hξ : IsZBGFFExtOn D U id ξ)
    {γ : Measure PlaneField} [IsProbabilityMeasure γ] (hγ : IsZBGFFExtOn D ⊤ id γ)
    (hγEq : ξ.map (fun T=>T+MP)=γ.map (fun T=>restrictDist U T+MP)) :
    let A : Window := ⟨thickening (7*r) K,isOpen_thickening⟩
    let X := collarWindow K r (3*r)
    let Y := collarWindow K (5*r) (7*r)
    let W := ((P.prod volume).map (model 1 h)).map (restrictDist A)
    let Q := (gffLaw U m).map (restrictDist A)
    let WK := (ν.map (fun T=>T+MW)).map (restrictDist A)
    let PK := (ξ.map (fun T=>T+MP)).map (restrictDist A)
    let d := ((Q.map (restrictDist Y)).rnDeriv (W.map (restrictDist Y)))∘restrictDist Y
    Q.rnDeriv W=ᵐ[W] d ∧ ∃ c : ℝ,0<c ∧ WK.withDensity d=ENNReal.ofReal c • PK := by
  intro A X Y W Q WK PK d
  have hAO' : A≤O := fun _ hz=>hAO.2 (subset_closure hz)
  have hOU' : O≤U := fun _ hz=>hOU.2 (subset_closure hz)
  have hAU := hAO'.trans hOU'
  have hKA : K⊆points A := self_subset_thickening (by positivity) K
  have hKU := hTK.trans (hKA.trans hAU)
  have hKO := hTK.trans (hKA.trans hAO')
  have hAne := hKne.mono hKA
  have hXA : X≤A := fun z hz=>thickening_mono (by linarith) K hz.1
  have hYA : Y≤A := fun z hz=>hz.1
  have hXD := (show X≤B from fun _ hz=>hXB.2 (subset_closure hz)).trans hBD
  have hYD := (show Y≤C from fun _ hz=>hYC.2 (subset_closure hz)).trans hCD
  have hXV := hXD.trans hDV
  have hYV := hYD.trans hDV
  have hBV := hBD.trans hDV
  have hCV := hCD.trans hDV
  have hmV : Harmonic (points V) (e.mean p s) := by rw [hV'];exact hb.1
  obtain ⟨mP,hmP,hRepP⟩ := grounded_represents_harmonic p s hU hDU hD hm hTrace hKU hMP
  obtain ⟨Pbase,hBase,hBaseG,hBaseEq⟩ := exists_proper_baseline_plane_model hU hm
  letI := hBase
  let P₀ := gffLaw U m
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_gffLaw hU
    ((continuousOn_of_harmonic hm).locallyIntegrableOn U.isOpen.measurableSet)
  have hRefs := seam_law_references hh.1 hU hV (zbAdmissible_mono hDU hU) hDU hm
    hAne hAO hOU' hOb hXA hYA hXB hYC hBne hBCne hBb hCb hBC hBD hCD hBV hCV hν hmV hMW hξ hmP hRepP
  haveI : SigmaFinite W := sigmaFinite_local_unpinned hh.1.measurable hAne
  haveI : SigmaFinite (W.map (restrictDist X)) := by
    change SigmaFinite ((((P.prod volume).map (model 1 h)).map (restrictDist A)).map (restrictDist X))
    rw [Measure.map_map (measurable_restrictDist X) (measurable_restrictDist A),
      show (restrictDist X : Fld A→Fld X)∘(restrictDist A : PlaneField→Fld A)=restrictDist X from
        funext (InteractingSLE.GFF.restrictDist_restrictDist hXA le_top)]
    exact sigmaFinite_local_unpinned hh.1.measurable hXne
  haveI : SigmaFinite (W.map (restrictDist Y)) := by
    change SigmaFinite ((((P.prod volume).map (model 1 h)).map (restrictDist A)).map (restrictDist Y))
    rw [Measure.map_map (measurable_restrictDist Y) (measurable_restrictDist A),
      show (restrictDist Y : Fld A→Fld Y)∘(restrictDist A : PlaneField→Fld A)=restrictDist Y from
        funext (InteractingSLE.GFF.restrictDist_restrictDist hYA le_top)]
    exact sigmaFinite_local_unpinned hh.1.measurable hYne
  let H := fun T : Fld A=>(restrictDist X T,restrictDist Y T)
  have hHm : Measurable H := (measurable_restrictDist X).prodMk (measurable_restrictDist Y)
  haveI : SigmaFinite (W.map H) := by
    apply SigmaFinite.of_map _ measurable_fst.aemeasurable
    rw [Measure.map_map measurable_fst hHm]
    exact inferInstanceAs (SigmaFinite (W.map (restrictDist X)))
  let μ := (gffLaw B (fun _=>0)).map (restrictDist X)
  let η := (gffLaw C (fun _=>0)).map (restrictDist Y)
  letI : IsProbabilityMeasure (gffLaw B (fun _=>0)) := isProbabilityMeasure_gffLaw
    (zbAdmissible_mono hBD (zbAdmissible_mono hDU hU)) locallyIntegrableOn_zero
  letI : IsProbabilityMeasure (gffLaw C (fun _=>0)) := isProbabilityMeasure_gffLaw
    (zbAdmissible_mono hCD (zbAdmissible_mono hDU hU)) locallyIntegrableOn_zero
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist X).aemeasurable).2 inferInstance
  letI : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff (measurable_restrictDist Y).aemeasurable).2 inferInstance
  let F := fun T : PlaneField=>restrictDist U T+regular U m
  let G := fun T : PlaneField=>restrictDist U T+MP
  have hFm : Measurable F := (measurable_add_fld _).comp (measurable_restrictDist U)
  have hGm : Measurable G := (measurable_add_fld _).comp (measurable_restrictDist U)
  have hνm : Measurable (fun T : PlaneField=>T+MW) := measurable_add_fld _
  let WJ := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 J.α)) x.2
  let WI := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 I.α)) x.2
  have hWJm : Measurable WJ := measurable_shift_eval.comp (measurable_snd.prodMk
    ((pinned_intensity_eq hh.1 J.α J.mass).2.1.measurable.comp measurable_fst))
  have hWIm : Measurable WI := measurable_shift_eval.comp (measurable_snd.prodMk
    ((pinned_intensity_eq hh.1 I.α I.mass).2.1.measurable.comp measurable_fst))
  have hWJlaw : (P.prod volume).map (restrictDist A∘WJ)=W := by
    rw [←Measure.map_map (measurable_restrictDist A) hWJm,(pinned_intensity_eq hh.1 J.α J.mass).2.2]
  have hWIlaw : (P.prod volume).map (restrictDist A∘WI)=W := by
    rw [←Measure.map_map (measurable_restrictDist A) hWIm,(pinned_intensity_eq hh.1 I.α I.mass).2.2]
  have hFlaw : Pbase.map (restrictDist A∘F)=Q := by rw [←Measure.map_map (measurable_restrictDist A) hFm,←hBaseEq]
  have hGlaw : γ.map (restrictDist A∘G)=PK := by rw [←Measure.map_map (measurable_restrictDist A) hGm,←hγEq]
  have hνlaw : ν.map (restrictDist A∘fun T=>T+MW)=WK := by rw [←Measure.map_map (measurable_restrictDist A) hνm]
  have hInside := seam_inside_readers J p s hU hUne hV hVne hDV hDU hDne hD hV' hOU hKO hTrace.isClosed
    hAO' hYD hh hBaseG hν hγ hm hb hψ S hMean isOpen_thickening (hAU : thickening (7*r) K⊆points U)
    J.Binner hψone hS hYne
  have hfI : Harmonic (points I.C) f := by
    intro z hz
    have hC : points I.C⊆(cthickening r K)ᶜ := fun z hz hzK=>Set.disjoint_left.1 I.Cclosed hzK (subset_closure hz)
    have he : f=ᶠ[𝓝 z] e.mean p s := by
      filter_upwards [I.C.isOpen.mem_nhds hz] with w hw
      exact hfEq (hC hw)
    exact (InnerProductSpace.harmonicAt_congr_nhds he).2 (hmV z (by
      rw [hV']; exact fun h=>hC hz (self_subset_cthickening K (hTK h))))
  let E : Window := ⟨(cthickening r K)ᶜ,isClosed_cthickening.isOpen_compl⟩
  let E' := E⊓U
  have hXE : X≤E := fun _ hz=>hz.2
  have hYE : Y≤E := fun z hz hzK=>hz.2 (cthickening_mono (by linarith) K hzK)
  have hXE' : X≤E' := le_inf hXE (hXA.trans hAU)
  have hYE' : Y≤E' := le_inf hYE (hYA.trans hAU)
  have hE'D : E'≤D := by change points E'⊆points D;rw [hD];exact fun z hz=>⟨hz.2,fun h=>hz.1 (self_subset_cthickening K (hTK h))⟩
  have hIV : I.C≤V := by
    change points I.C⊆points V
    rw [hV']
    exact fun z hz hk=>Set.disjoint_left.1 I.Cclosed (self_subset_cthickening K (hTK hk)) (subset_closure hz)
  have hMWf : Represents MW (points E) f := by
    intro φ hφ
    rw [hMW φ (hφ.trans (by rw [hV'];exact fun z hz hk=>hz (self_subset_cthickening K (hTK hk))))]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change e.mean p s z*φ z=f z*φ z
      by_cases hz : z∈tsupport φ
      · rw [hfEq (hφ hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero,mul_zero]
  obtain ⟨T,hT,hTs⟩ := sourceTerm_test p s hm hb hTrace.isClosed hKU hθ
  have hA_X : points X⊆points X∪(closure (points I.C))ᶜ := subset_union_left
  have hOutPlane := seam_plane_outside I hV hVne hIV le_rfl hXV hXE hA_X subset_rfl hXne hh hν hMWf
    hf hfV hfEnergy hL hfBound hfI
  have hOutProper := seam_proper_outside I p s hU hUne hDU hDne hD hTK hr (hXA.trans hAU) hE'D
    le_rfl hXE' hA_X inf_le_left hTrace.isClosed hKU hBaseG hγ hm hb hθ hθsup T hT hMP
  have hSelf {L : Window} (x : Fld L) : restrictDist L x=x := by
    apply fld_ext
    intro φ
    rw [restrictDist_apply]
    congr 1
    ext z
    rw [coe_testIncl le_rfl]
  refine full_seam_scalar hXA hYA (μ:=μ) (ν:=η) hRefs.1 H rfl hRefs.2.1 hRefs.2.2.1 hRefs.2.2.2.1 hRefs.2.2.2.2 ?_ ?_ ?_ ?_
  · intro φ
    obtain ⟨k,v,hk,h₁,h₂,_,_,_,_,_⟩ := hInside φ
    have h₁' := given_reader_push_retained le_top hYA le_rfl hWJm φ hk h₁
    have h₂' := given_reader_push_retained hAU hYA le_rfl hFm φ hk h₂
    rw [hWJlaw] at h₁'
    rw [hFlaw] at h₂'
    exact ⟨k,v,hk,by simpa only [hSelf] using h₁',by simpa only [hSelf] using h₂'⟩
  · intro φ
    obtain ⟨_,_,_,_,_,k,v,hk,h₁,h₂⟩ := hInside φ
    have h₁' := given_reader_push_retained le_top hYA le_rfl hνm φ hk h₁
    have h₂' := given_reader_push_retained hAU hYA le_rfl hGm φ hk h₂
    rw [hνlaw] at h₁'
    rw [hGlaw] at h₂'
    exact ⟨k,v,hk,by simpa only [hSelf] using h₁',by simpa only [hSelf] using h₂'⟩
  · intro φ
    obtain ⟨k,v,hk,h₁,h₂⟩ := hOutPlane (testIncl Y E φ)
    have he₁ (x : PlaneField) : restrictDist E x (testIncl Y E φ)=restrictDist Y x φ := by
      calc
        _=restrictDist Y (restrictDist E x) φ := (restrictDist_apply _ _ _).symm
        _=_ := congrArg (fun T : Fld Y=>T φ) (InteractingSLE.GFF.restrictDist_restrictDist hYE le_top x)
    simp only [hSelf,he₁] at h₁ h₂
    have h₁' := given_reader_push_retained le_top hXA hYA hWIm φ hk h₁
    have h₂' := given_reader_push_retained le_top hXA hYA hνm φ hk h₂
    rw [hWIlaw] at h₁'
    rw [hνlaw] at h₂'
    exact ⟨k,v,hk,h₁',h₂'⟩
  · intro φ
    obtain ⟨k,v,hk,h₁,h₂⟩ := hOutProper (testIncl Y E' φ)
    have he₁ (x : Fld U) : restrictDist E' x (testIncl Y E' φ)=restrictDist Y x φ := by
      calc
        _=restrictDist Y (restrictDist E' x) φ := (restrictDist_apply _ _ _).symm
        _=_ := congrArg (fun T : Fld Y=>T φ) (InteractingSLE.GFF.restrictDist_restrictDist hYE' inf_le_right x)
    simp only [hSelf,he₁] at h₁ h₂
    have h₁' := given_reader_push_retained hAU hXA hYA hFm φ hk h₁
    have h₂' := given_reader_push_retained hAU hXA hYA hGm φ hk h₂
    rw [hFlaw] at h₁'
    rw [hGlaw] at h₂'
    exact ⟨k,v,hk,h₁',h₂'⟩

end IGBlueprint.Lib.N22_1.HullForm

end

end
