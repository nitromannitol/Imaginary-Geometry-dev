import IGBlueprint.Lib.N22_1SeamCollarData
import IGBlueprint.Lib.N22_1BaselineScalarReader
import IGBlueprint.Lib.N22_1InnerKilledScalar
import IGBlueprint.Lib.N22_1SplitScalarReaderGeneral
import IGBlueprint.Lib.N22_1GroundSourceSupport
import IGBlueprint.Lib.N22_1CandidateLaw

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution N21_2

/-- Full inner-side conditional comparisons for the fixed retained
window, before and after killing the actual stopped trace. -/
theorem seam_inside_readers {Ω Ξ Ξ' Ξ'' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace Ξ'']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {R : Measure Ξ'} [IsProbabilityMeasure R] {S : Measure Ξ''} [IsProbabilityMeasure S]
    {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D V O : Window} {e : PlaneRay} (p : Seed) (s : ℝ)
    (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    (hV : ZBAdmissible V) (hVne : (points V).Nonempty)
    (hDV : D≤V) (hDU : D≤U) (hDne : (points D).Nonempty)
    (hD : points D=points U\e.trace s) (hV' : points V=(e.trace s)ᶜ)
    (hOU : insideCompactly O U) (hKO : e.trace s⊆points O) (hK : IsClosed (e.trace s))
    (hAO : thickening d K⊆points O) (hYD : collarWindow K a d≤D)
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn U ⊤ g Q)
    {k : Ξ'→PlaneField} (hk : IsZBGFFExtOn V ⊤ k R)
    {l : Ξ''→PlaneField} (hl : IsZBGFFExtOn D ⊤ l S)
    {m ψ : ℂ→ℝ} (hm : Harmonic (points U) m) (hb : e.hasBanks p s)
    (hψ : plateau (e.trace s) U ψ 1)
    {MW : PlaneField} {MP : Fld U} (T : Test U)
    (hMean : MP=restrictField U MW+regular U (fun z=>(1-ψ z)*(m z-e.mean p s z))+
      ambientCovDist hUne hU hDU T)
    {N : Set ℂ} (hN : IsOpen N) (hNU : N⊆points U)
    (hBN : points J.B⊆N) (hOne : EqOn ψ 1 N)
    (hT : (T:ℂ→ℝ)=e.sourceTerm p s m ψ)
    (hYne : (points (collarWindow K a d)).Nonempty) :
    let A : Window := ⟨thickening d K,isOpen_thickening⟩
    let Y := collarWindow K a d
    let W := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 J.α)) x.2
    let F := fun x : Ξ=>restrictDist U (g x)+regular U m
    let WK := fun x : Ξ'=>k x+MW
    let PK := fun x : Ξ''=>restrictDist U (l x)+MP
    ∀ φ : Test A, ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist Y∘W) (fun x=>restrictDist A (W x) φ) (fun y=>gaussianReal (r y) v) ∧
      Given Q (restrictDist Y∘F) (fun x=>restrictDist A (F x) φ) (fun y=>gaussianReal (r y) v) ∧
      ∃ r' : Fld Y→ℝ,∃ v' : ℝ≥0,Measurable r' ∧
      Given R (restrictDist Y∘WK) (fun x=>restrictDist A (WK x) φ) (fun y=>gaussianReal (r' y) v') ∧
      Given S (restrictDist Y∘PK) (fun x=>restrictDist A (PK x) φ) (fun y=>gaussianReal (r' y) v') := by
  intro A Y W F WK PK
  have hOU' : O≤U := fun _ hz=>hOU.2 (subset_closure hz)
  have hAU : A≤U := hAO.trans hOU'
  have hYA : Y≤A := fun _ hz=>hz.1
  have hYU : Y≤U := hYA.trans hAU
  have hYO : Y≤O := hYA.trans hAO
  have hBO : J.B≤O := J.Binner.trans hAO
  have hBU : J.B≤U := hBO.trans hOU'
  have hBD : points V∩points J.B⊆points D := by
    rw [hV',hD]
    exact fun z hz=>⟨hBU hz.2,hz.1⟩
  have hTS : Disjoint (tsupport T) (points J.B) := by
    rw [hT]
    exact (ground_source_support p s hm hb hN hNU hOne).2.mono_right hBN
  have hWm : Measurable W := (measurable_shift_eval.comp
    (measurable_snd.prodMk ((pinned_intensity_eq hh.1 J.α J.mass).2.1.measurable.comp measurable_fst)))
  have hFm : Measurable F := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hg.measurable)
  have hWKm : Measurable WK := (measurable_add_fld _).comp hk.measurable
  have hPKm : Measurable PK := (measurable_add_fld _).comp ((measurable_restrictDist U).comp hl.measurable)
  -- The only infinite observation law is the unpinned plane intensity.
  haveI : SigmaFinite ((P.prod volume).map (restrictDist Y∘W)) := by
    rw [←Measure.map_map (measurable_restrictDist Y) hWm,
      (pinned_intensity_eq hh.1 J.α J.mass).2.2]
    exact sigmaFinite_local_unpinned hh.1.measurable hYne
  have hRead : ∀ φ : Test A,Disjoint (tsupport φ) (points J.C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist Y∘W) (fun x=>W x (testIncl A ⊤ φ)) (fun y=>gaussianReal (r y) v) ∧
      Given Q (restrictDist Y∘F) (fun x=>F x (testIncl A U φ)) (fun y=>gaussianReal (r y) v) := by
    intro φ hφ
    have hφO : tsupport (testIncl A U φ)⊆points O := by rw [coe_testIncl hAU];exact φ.tsupport_subset.trans hAO
    have hφC : Disjoint (tsupport (testIncl A U φ)) (points J.C) := by rw [coe_testIncl hAU];exact hφ
    have hφP : testIncl U ⊤ (testIncl A U φ)=testIncl A ⊤ φ := by ext z;rw [coe_testIncl le_top,coe_testIncl hAU,coe_testIncl le_top]
    obtain ⟨r,v,hr,h₁,h₂⟩ := baseline_scalar_reader hh hU hUne J.adm J.Vne hBU hYU J.disj
      hOU hBO hYO hg hm J.εpos J.nbhd J.VZ J.α J.mass J.anchor_in_collar J.anchor_disjoint_germ J.αnbhd
      J.ψsmooth J.θsmooth J.ψgrad J.θgrad J.ψside J.θside J.abs_ψ J.abs_θ J.transition J.Zcollar
      (testIncl A U φ) hφO hφC
    rw [hφP] at h₁
    exact ⟨r,v,hr,h₁,h₂⟩
  have hReadK : ∀ φ : Test A,Disjoint (tsupport φ) (points J.C)→
      ∃ r : Fld Y→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given R (restrictDist Y∘WK) (fun x=>WK x (testIncl A ⊤ φ)) (fun y=>gaussianReal (r y) v) ∧
      Given S (restrictDist Y∘PK) (fun x=>PK x (testIncl A U φ)) (fun y=>gaussianReal (r y) v) := by
    intro φ hφ
    have hφO : tsupport (testIncl A U φ)⊆points O := by rw [coe_testIncl hAU];exact φ.tsupport_subset.trans hAO
    have hφC : Disjoint (tsupport (testIncl A U φ)) (points J.C) := by rw [coe_testIncl hAU];exact hφ
    have hφP : testIncl U ⊤ (testIncl A U φ)=testIncl A ⊤ φ := by ext z;rw [coe_testIncl le_top,coe_testIncl hAU,coe_testIncl le_top]
    obtain ⟨r,v,hr,h₁,h₂⟩ := inner_killed_scalar_reader p s hU hUne hV hVne hDV hDU hDne hD hBD hYD
       hOU hKO hYO hK hk hl hm hb hψ T hMean hN (fun z hz=>⟨hBO hz,hBN hz⟩) hOne hTS J.disj
       J.ψsmooth J.θsmooth J.ψgrad J.θgrad J.abs_ψ J.abs_θ J.ψside J.θside (J.transition.trans J.Zcollar)
       (testIncl A U φ) hφO hφC
    rw [hφP] at h₁
    exact ⟨r,v,hr,h₁,h₂⟩
  have hBase := common_scalar_reader_of_split (A:=A) (C:=J.C) le_top hAU le_top hYU
    ((measurable_restrictDist Y).comp hWm) ((measurable_restrictDist Y).comp hFm)
    hWm hFm (fun _=>rfl) (fun _=>rfl) J.inner_retained_split hRead
  have hKilled := common_scalar_reader_of_split (A:=A) (C:=J.C) le_top hAU le_top hYU
    ((measurable_restrictDist Y).comp hWKm) ((measurable_restrictDist Y).comp hPKm)
    hWKm hPKm (fun _=>rfl) (fun _=>rfl) J.inner_retained_split hReadK
  intro φ
  obtain ⟨r,v,hr,h₁,h₂⟩ := hBase φ
  obtain ⟨r',v',hr',h₃,h₄⟩ := hKilled φ
  exact ⟨r,v,hr,h₁,h₂,r',v',hr',h₃,h₄⟩

end IGBlueprint.Lib.N22_1
