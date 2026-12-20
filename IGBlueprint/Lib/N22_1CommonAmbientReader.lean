import IGBlueprint.Lib.N22_1AmbientReaderGeneral
import IGBlueprint.Lib.N22_1CommonGaussian

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped RealInnerProductSpace ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss LQGMetric.MarkovGermVer
namespace IGBlueprint.Lib.N22_1
open IGBlueprint InteractingSLE.GFF

/-- Two intrinsic killed Gaussian fields with common collar projection
tests, equal residual variances and a convergent tested mean difference
have exactly the same conditional scalar Gaussian kernel. -/
theorem common_ambient_reader_of_projection {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {V D Y : Window} (hV : ZBAdmissible V) (hD : ZBAdmissible D)
    {h : Ω→PlaneField} (hh : IsZBGFFExtOn V ⊤ h P)
    {g : Ξ→PlaneField} (hg : IsZBGFFExtOn D ⊤ g Q)
    {H : Ω→Fld Y} (hH : Measurable H) (M : Fld Y)
    (hH' : ∀ ω ψ,H ω ψ=h ω (testIncl Y ⊤ ψ)+M ψ)
    {G : Ξ→Fld Y} (hG : Measurable G) (N : Fld Y)
    (hG' : ∀ ω ψ,G ω ψ=g ω (testIncl Y ⊤ ψ)+N ψ)
    (φ : PlaneTest) (χ : ℕ→Test Y)
    (w : gradClosure V (zeroSpace V)) (v : gradClosure D (zeroSpace D))
    (hw : ∀ ψ : Test Y,⟪ambientVector V (testIncl Y ⊤ ψ),w⟫=0)
    (hv : ∀ ψ : Test Y,⟪ambientVector D (testIncl Y ⊤ ψ),v⟫=0)
    (hn : ‖w‖=‖v‖)
    (hW : Tendsto (fun i=>ambientVector V (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector V φ-w)))
    (hV' : Tendsto (fun i=>ambientVector D (testIncl Y ⊤ (χ i))) atTop
      (𝓝 (ambientVector D φ-v)))
    (m n : ℝ) (hM : Tendsto (fun i=>N (χ i)-M (χ i)) atTop (𝓝 (n-m))) :
    ∃ r : Fld Y→ℝ,Measurable r ∧
      Given P H (fun ω=>h ω φ+m) (fun y=>gaussianReal (r y) (‖v‖^2).toNNReal) ∧
      Given Q G (fun ω=>g ω φ+n) (fun y=>gaussianReal (r y) (‖v‖^2).toNNReal) := by
  obtain ⟨X,E,hE,hEI,hEL,hX,hEval⟩ := ambient_reader_data_of_orth hV hh M hH' φ χ w hw hW
  obtain ⟨Z,F,hF,hFI,hFL,hZ,hGval⟩ := ambient_reader_data_of_orth hD hg N hG' φ χ v hv hV'
  rw [hn] at hEL
  exact common_conditional_gaussian_reader hH hG (fun i=>measurable_distOn_apply (χ i))
    (fun i=>M (χ i)) (fun i=>N (χ i)) m n hX hZ hM hE hF hEI hFI _ hEL hFL
    (hEval.mono fun _ hx=>congrArg (fun z=>z+m) hx) (hGval.mono fun _ hx=>congrArg (fun z=>z+n) hx)

end IGBlueprint.Lib.N22_1
