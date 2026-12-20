import IGBlueprint.Lib.N22_1ForwardSeamLaw
import IGBlueprint.Lib.N22_1AbsoluteExitLaw
import IGBlueprint.Lib.N22_1StoppedTraceBound
import IGBlueprint.Lib.N30_1PastGeometry

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N25_2

/-- Apply the fixed deterministic seam to every marked stop of
an actual absolute compact-exit law. The target proper mean
and Gaussian certificate may be chosen separately at each sample. -/
theorem forward_exit_certificates {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→PlaneField} (hh : IsNormalizedWPGFF h P)
    {U V O : Window} (G : ExitSeamSetup U O (closure (points V)))
    (hV : exitWindow V U) (hU : ZBAdmissible U) (hUne : (points U).Nonempty)
    {m : ℂ→ℝ} (hm : Harmonic (points U) m)
    (Lw : Kernel (Fld G.Y) (Fld G.E)) [IsMarkovKernel Lw]
    (hLw : Given ((P.prod volume).map (model 1 h)) (restrictDist G.Y) (restrictDist G.E) Lw)
    (Lp : Kernel (Fld G.Y) (Fld G.EU)) [IsMarkovKernel Lp]
    (hLp : Given (gffLaw U m) (restrictDist G.Y) (restrictDist G.EU) Lp)
    {p : Seed} {J : Measure (PlaneRay×PlaneField)} (hJ : AbsoluteExitLaw p V J)
    {τ : PlaneRay→ℝ} (hτ : RecordStop (J.map Prod.fst) PlaneRay.absolute τ)
    (hbound : ∀ᵐ x∂J,τ x.1≤x.1.exitTime V) :
    let W₀ := (P.prod volume).map (model 1 h)
    let P₀ := gffLaw U m
    let W' := W₀.map (restrictDist G.A)
    let P' := P₀.map (restrictDist G.A)
    let d := ((P'.map (restrictDist G.Y)).rnDeriv (W'.map (restrictDist G.Y)))∘restrictDist G.Y
    let R := markedObservation τ
    SigmaFinite (J.map R) ∧
    ∃ K : Kernel MarkedHistory PlaneField,∃ _ : IsMarkovKernel K,Given J R Prod.snd K ∧
      ∀ᵐ x∂J,Given W₀ (restrictDist G.A) id (G.planeGlue Lw) ∧
        Given P₀ (restrictDist G.A) id (G.properGlue Lp) ∧
        Given (K (R x)) (restrictDist G.A) (restrictDist G.E)
          (Lw.comap (restrictDist G.Y) (measurable_restrictDist _)) ∧
        (P'.rnDeriv W'=ᵐ[W'] d) ∧
        ∃ Q : Measure (Fld U),IsProbabilityMeasure Q ∧ Given Q (restrictDist G.A) id (G.properGlue Lp) ∧
          (∃ MP : Fld U,x.1.grounded p m (τ x.1) MP ∧ ∀ φ : Test U,
            (Q.map (fun g=>g φ))=gaussianReal (MP φ) (greenCov (points U\x.1.trace (τ x.1)) φ φ).toNNReal) ∧
          ∃ c : ℝ,0<c ∧ ((K (R x)).map (restrictDist G.A)).withDensity d=ENNReal.ofReal c • Q.map (restrictDist G.A) := by
  intro W₀ P₀ W' P' d R
  obtain ⟨hFin,K,hK,M,hM,hGiven,hChar,hRep⟩ := hJ.2.2 τ hτ hbound
  letI := hK
  refine ⟨hFin,K,hK,hGiven,?_⟩
  have hAll : ∀ᵐ x∂J,∀ c : CoordJ,(K (R x)).map (fun g=>g (comb ⊤ c))=
      gaussianReal (M (R x) (comb ⊤ c))
        (greenCov (x.1.outside (τ x.1)) (comb ⊤ c) (comb ⊤ c)).toNNReal :=
    ae_all_iff.2 (fun c=>hChar _)
  filter_upwards [hJ.2.1,hbound,hAll,hRep] with x hx ht hc hRep'
  have he : x.1.admissibleTo (τ x.1) :=
    ⟨N30_1PastGeometry.geometricTo_mono hx.2.1.1 ht,fun s t hst h₂=>hx.2.1.2 s t hst (h₂.trans ht)⟩
  have hTK := stopped_trace_subset_closure hV.1 hx.1 hx.2.1 ht
  have hne : (closure (points V)).Nonempty := ⟨0,subset_closure hV.1⟩
  exact forward_seam_law hh G hV.2.2.1 hne hU hUne hm Lw hLw Lp hLp p (τ x.1) he hTK hRep'.1 hRep'.2 hc

end IGBlueprint.Lib.N22_1
