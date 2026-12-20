import IGBlueprint.Lib.N22_1PlaneReaderData
import IGBlueprint.Lib.N22_1AmbientReaderGeneral
import IGBlueprint.Lib.N22_1CommonShiftGaussian
import IGBlueprint.Lib.N22_1PinnedIntensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_2 InteractingSLE.GFF

/-- A common energy projection for the plane and a proper killed
field gives the actual common scalar conditional law at the observed
collar. The harmonic/distributional mean pairing enters only through
its limit along the common collar tests. -/
theorem plane_proper_reader_of_projection {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {h : Ω→PlaneField} (hh : IsWholePlaneGFF h P)
    {D Y : Window} (hD : ZBAdmissible D) {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    (α : PlaneTest) (hα : mass α=1) (hαY : tsupport α⊆points Y)
    {H : Ω→Fld Y} (hH : Measurable H)
    (hH' : ∀ ω ψ,H ω ψ=pairProc h (pinZeroTest α hα (testIncl Y ⊤ ψ)) ω)
    {G : Ξ→Fld Y} (hG : Measurable G) (M : Fld Y)
    (hG' : ∀ ω ψ,G ω ψ=g ω (testIncl Y ⊤ ψ)+M ψ)
    (φ : PlaneTest) (χ : ℕ→Test Y) (hc : ∀ i,mass (χ i)=mass φ)
    (w : Lp ℝ 2 P) (v : gradClosure D (zeroSpace D))
    (hw : w∈gaussSpace (pairProc h) (memLp_pair hh)) (hwY : w∈(germSpan hh (points Y))ᗮ)
    (hv : ∀ ψ : Test Y,⟪ambientVector D (testIncl Y ⊤ ψ),v⟫=0)
    (hn : ‖w‖=‖v‖)
    (hPlane : Tendsto (fun i=>(memLp_pair hh (pinZeroTest α hα (testIncl Y ⊤ (χ i)))).toLp
        (pairProc h (pinZeroTest α hα (testIncl Y ⊤ (χ i))))) atTop
      (𝓝 ((memLp_pair hh (pinZeroTest α hα φ)).toLp (pairProc h (pinZeroTest α hα φ))-w)))
    (hProper : Tendsto (fun i=>ambientVector D (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector D φ-v)))
    (m : ℝ) (hM : Tendsto (fun i=>M (χ i)) atTop (𝓝 m)) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given (P.prod volume) (fun x=>shift (H x.1) x.2)
        (fun x=>pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2)
        (fun y=>gaussianReal (r y) (‖v‖^2).toNNReal) ∧
      Given Q G (fun ω=>g ω φ+m) (fun y=>gaussianReal (r y) (‖v‖^2).toNNReal) := by
  obtain ⟨X,E,hE,hEI,hEL,hX,hEval⟩ := plane_reader_data hh α hα hαY hH' φ χ w hw hwY hPlane
  obtain ⟨Z,F,hF,hFI,hFL,hZ,hGval⟩ := ambient_reader_data_of_orth hD hg M hG' φ χ v hv hProper
  rw [hn] at hEL
  have he : ∀ᵐ x∂P.prod (volume:Measure ℝ),
      pairProc h (pinZeroTest α hα φ) x.1+mass φ*x.2=X x.1+E x.1+0+mass φ*x.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hEval] with x hx
    rw [hx,add_zero]
  have hf : (fun ω=>g ω φ+m)=ᵐ[Q] fun ω=>Z ω+F ω+m :=
    hGval.mono (fun _ hx=>congrArg (fun z=>z+m) hx)
  exact common_shifted_conditional_gaussian hH hG χ (mass φ) hc (fun _=>0) (fun i=>M (χ i))
    0 m (by simpa using hX) hZ (by simpa using hM) hE hF hEI hFI _ hEL hFL he hf

end IGBlueprint.Lib.N22_1
