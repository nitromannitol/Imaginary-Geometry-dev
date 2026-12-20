import IGBlueprint.Lib.N22_1SeamCollarData
import IGBlueprint.Lib.N22_1OuterPlaneRetained
import IGBlueprint.Lib.N22_1SplitRetainedExterior
import IGBlueprint.Lib.N22_1CandidateLaw
import IGBlueprint.Lib.N22_1ExteriorEnergyRep

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N25_2 N21_2 N30_2EnergyDistribution N30_2EnergyTesting

/-- The whole-plane exterior conditional field depends on the
same observed collar before and after killing the compact trace. -/
theorem seam_plane_outside {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {K : Set ℂ} {a d : ℝ} (J : SeamCollarData K a d)
    {D A E : Window}
    (hD : ZBAdmissible D) (hDne : (points D).Nonempty)
    (hCD : J.C≤D)
    (hYA : collarWindow K a d≤A) (hYD : collarWindow K a d≤D)
    (hYE : collarWindow K a d≤E)
    (hA : points A⊆points (collarWindow K a d)∪(closure (points J.C))ᶜ)
    (hE : points E⊆(cthickening a K)ᶜ) (hAne : (points A).Nonempty)
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {M : PlaneField} {f : ℂ→ℝ} (hM : Represents M (points E) f)
    (hf : smooth f) (hfD : tsupport f⊆points D)
    (hEnergy : Integrable (fun z=>‖fderiv ℝ f z‖^2))
    {C : ℝ} (hC : 0≤C) (hBound : ∀ z,|f z|≤C)
    (hH : Harmonic (points J.C) f) :
    let W := fun x : Ω×ℝ=>shift (shift (h x.1) (-h x.1 J.α)) x.2
    let G := fun x : Ξ=>g x+M
    ∀ φ : Test E,∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist A∘W) (fun x=>restrictDist E (W x) φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given Q (restrictDist A∘G) (fun x=>restrictDist E (G x) φ)
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
  intro W G
  obtain ⟨u,hu,hPair⟩ := exterior_energy_rep hh.1 hD hDne hf hfD hEnergy hC hBound
  have hWm : Measurable W := measurable_shift_eval.comp
    (measurable_snd.prodMk ((pinned_intensity_eq hh.1 J.α J.mass).2.1.measurable.comp measurable_fst))
  have hGm : Measurable G := (measurable_add_fld M).comp hg.measurable
  haveI : SigmaFinite ((P.prod volume).map (restrictDist A∘W)) := by
    rw [←Measure.map_map (measurable_restrictDist A) hWm,
      (pinned_intensity_eq hh.1 J.α J.mass).2.2]
    exact sigmaFinite_local_unpinned hh.1.measurable hAne
  have hRead : ∀ φ : Test E,Disjoint (tsupport φ) (points J.B)→
      ∃ r : Fld (collarWindow K a d)→ℝ,∃ v : ℝ≥0,Measurable r ∧
      Given (P.prod volume) (restrictDist A∘W) (fun x=>W x (testIncl E ⊤ φ))
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) ∧
      Given Q (restrictDist A∘G) (fun x=>G x (testIncl E ⊤ φ))
        (fun y=>gaussianReal (r (restrictDist (collarWindow K a d) y)) v) := by
    intro φ hφ
    have hφE : tsupport (testIncl E ⊤ φ)⊆points E := by rw [coe_testIncl le_top];exact φ.tsupport_subset
    have hφB : Disjoint (tsupport (testIncl E ⊤ φ)) (points J.B) := by rw [coe_testIncl le_top];exact hφ
    exact outer_plane_retained_reader hh hD hDne hD hCD J.adm J.Vne hCD hYD hYA hA J.disj.symm
      hg hM hYE hu hH hPair J.εpos J.nbhd J.VZ J.α J.mass J.anchor_in_collar J.anchor_disjoint_germ J.αC J.αnbhd
      J.θsmooth J.ψsmooth J.θgrad J.ψgrad J.θside J.ψside J.abs_θ J.abs_ψ J.transition_swap J.Zcollar
      (testIncl E ⊤ φ) hφE hφB
  exact common_retained_scalar_reader_of_split le_top le_top le_top le_top hYA
    ((measurable_restrictDist A).comp hWm) ((measurable_restrictDist A).comp hGm)
    hWm hGm (fun _=>rfl) (fun _=>rfl)
    ((inter_subset_inter_left _ hE).trans J.exterior_retained_split) hRead

end IGBlueprint.Lib.N22_1
