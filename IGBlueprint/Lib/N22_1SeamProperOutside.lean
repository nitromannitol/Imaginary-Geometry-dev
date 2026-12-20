import IGBlueprint.Lib.N22_1SeamCollarData
import IGBlueprint.Lib.N22_1OuterProperRetained
import IGBlueprint.Lib.N22_1SplitRetainedExterior
import IGBlueprint.Lib.N22_1GroundSourceSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N30_2EnergyDistribution

/-- Given the retained field, every exterior proper-field scalar
reader depends on the common collar alone and agrees after killing
the actual stopped trace. -/
theorem seam_proper_outside {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {U D A E : Window} {e : PlaneRay} (p : Seed) (s : ℝ)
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

end IGBlueprint.Lib.N22_1
